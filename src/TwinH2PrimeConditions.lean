import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter Finset Real
open scoped BigOperators

namespace TwinH2.PrimeConditions

/-- Centred contribution of a single integer to a class modulo q. -/
noncomputable def classDefect (q r p : ℕ) : ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient : ℝ)

theorem abs_classDefect_le_one {q : ℕ} (hq : 0 < q) (r p : ℕ) :
    |classDefect q r p| ≤ 1 := by
  have hnat : 1 ≤ q.totient := Nat.totient_pos.mpr hq
  have hφ : (1:ℝ) ≤ (q.totient:ℝ) := by exact_mod_cast hnat
  have hpos : (0:ℝ) < (q.totient:ℝ) := by linarith
  have hlo : 0 ≤ (1:ℝ) / (q.totient:ℝ) := by positivity
  have hhi : (1:ℝ) / (q.totient:ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  unfold classDefect
  split_ifs <;> rw [abs_le] <;> constructor <;> (try simp only [zero_div]) <;> linarith

/-- Deleting primes dividing an auxiliary modulus changes a bounded sum by at most ω(d). -/
theorem prime_deletion_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {d : ℕ}
    (hd : d ≠ 0) (f : ℕ → ℝ) (hf : ∀ p ∈ s, |f p| ≤ 1) :
    |(∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p| ≤
      (d.primeFactors.card : ℝ) := by
  classical
  let bad := s.filter (fun p => ¬p.Coprime d)
  have hsub : bad ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hps, hnc⟩ := Finset.mem_filter.mp hp
    have hpprime := hs p hps
    have hdvd : p ∣ d := by
      by_contra hn
      exact hnc (hpprime.coprime_iff_not_dvd.mpr hn)
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hdvd, hd⟩
  have hpart := Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime d) f
  have he : (∑ p ∈ s.filter (fun p => p.Coprime d), f p) - ∑ p ∈ s, f p =
      -(∑ p ∈ bad, f p) := by
    rw [← hpart]
    dsimp only [bad]
    abel
  rw [he, abs_neg]
  calc
    _ ≤ ∑ p ∈ bad, |f p| := by simpa only [Real.norm_eq_abs] using (norm_sum_le bad f)
    _ ≤ ∑ _ ∈ bad, (1:ℝ) := Finset.sum_le_sum (fun p hp => hf p (Finset.mem_filter.mp hp).1)
    _ = (bad.card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast (Finset.card_le_card hsub)

/-- The auxiliary-coprimality version of Siegel–Walfisz reduces to the ordinary prime version
with a finite, explicit additive correction. -/
theorem siegelWalfisz_auxiliary (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {q d : ℕ} (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤
      |∑ p ∈ s, classDefect q r p| + (d.primeFactors.card:ℝ) := by
  have h := prime_deletion_bound s hs hd (classDefect q r)
    (fun p _ => abs_classDefect_le_one hq r p)
  let u := ∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p
  let v := ∑ p ∈ s, classDefect q r p
  change |u - v| ≤ _ at h
  change |u| ≤ |v| + _
  calc
    |u| = |(u-v) + v| := by rw [sub_add_cancel]
    _ ≤ |u-v| + |v| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A fixed power-size prime in the short box eventually satisfies the roughness cutoff
X ^ (1 / (log log X)^3), uniformly over exponents above η. -/
theorem short_prime_rough_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ ν : ℝ, η ≤ ν → ∀ p : ℕ, p.Prime → X ^ ν < (p:ℝ) →
      X ^ (1 / (Real.log (Real.log X)) ^ 3) < (p.minFac : ℝ) := by
  have ht : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [(Filter.tendsto_atTop.mp ht) (max 1 (1/η)), eventually_ge_atTop (1:ℝ)]
    with X hll hX
  intro ν hν p hp hbox
  let L := Real.log (Real.log X)
  have hL : 1 ≤ L := (le_max_left _ _).trans hll
  have hI : 1 / η ≤ L := (le_max_right _ _).trans hll
  have hLp : 0 < L := by linarith
  have hLcube : L ≤ L ^ 3 := by
    calc
      L ≤ L * L := le_mul_of_one_le_right hLp.le hL
      _ ≤ (L * L) * L := le_mul_of_one_le_right (mul_nonneg hLp.le hLp.le) hL
      _ = _ := by ring
  have hηL : 1 ≤ L * η := (div_le_iff₀ hη).mp hI
  have hr : (1:ℝ) / L ^ 3 ≤ η := by
    apply (div_le_iff₀ (pow_pos hLp 3)).mpr
    exact hηL.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hLcube hη.le)
  rw [hp.minFac_eq]
  exact (Real.rpow_le_rpow_of_exponent_le hX (hr.trans hν)).trans_lt hbox

end TwinH2.PrimeConditions
