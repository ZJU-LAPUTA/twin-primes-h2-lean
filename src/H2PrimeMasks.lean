import H2ConvolutionMean
import H2PScale

/-!
# Uniform prime-mask cost below the square of the prime cutoff

A multiplier k below T^2 has at most one distinct prime divisor at least T.
For unit-bounded character values, deleting those primes costs at most one.
This avoids a divisor-function loss in the small-conductor part of the value
convolution mean.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

theorem prime_bad_mask_card_le_one (S : Finset ℕ) {T : ℝ} {k : ℕ}
    (hT : 0 ≤ T) (hk : 0 < k) (hkT : (k : ℝ) < T ^ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ T ≤ (p : ℝ)) :
    (S.filter (fun p => ¬ p.Coprime k)).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpS, hpbad⟩ := mem_filter.mp hp
  obtain ⟨hqS, hqbad⟩ := mem_filter.mp hq
  obtain ⟨hpp, hpT⟩ := hS p hpS
  obtain ⟨hqp, hqT⟩ := hS q hqS
  by_contra hne
  have hpdiv : p ∣ k := by
    by_contra h
    exact hpbad (hpp.coprime_iff_not_dvd.mpr h)
  have hqdiv : q ∣ k := by
    by_contra h
    exact hqbad (hqp.coprime_iff_not_dvd.mpr h)
  have hcop : p.Coprime q := (Nat.coprime_primes hpp hqp).mpr hne
  have hprod : p * q ≤ k := Nat.le_of_dvd hk
    (hcop.mul_dvd_of_dvd_of_dvd hpdiv hqdiv)
  have hprodReal : (p : ℝ) * q ≤ k := by exact_mod_cast hprod
  have hlow : T * T ≤ (p : ℝ) * q := mul_le_mul hpT hqT hT (by positivity)
  nlinarith

theorem prime_mask_difference_le_one (S : Finset ℕ) {T : ℝ} {k q : ℕ}
    (hT : 0 ≤ T) (hk : 0 < k) (hkT : (k : ℝ) < T ^ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ T ≤ (p : ℝ)) (chi : DirichletCharacter ℂ q) :
    ‖(∑ p ∈ S.filter (fun p => p.Coprime k), chi (p : ZMod q)) -
      ∑ p ∈ S, chi (p : ZMod q)‖ ≤ 1 := by
  have hcard := prime_bad_mask_card_le_one S hT hk hkT hS
  have hsplit := sum_filter_add_sum_filter_not S (fun p => p.Coprime k)
    (fun p => chi (p : ZMod q))
  calc
    _ = ‖-(∑ p ∈ S.filter (fun p => ¬p.Coprime k), chi (p : ZMod q))‖ := by
      congr 1
      rw [← hsplit]
      ring
    _ = ‖∑ p ∈ S.filter (fun p => ¬p.Coprime k), chi (p : ZMod q)‖ := norm_neg _
    _ ≤ ∑ p ∈ S.filter (fun p => ¬p.Coprime k), ‖chi (p : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S.filter (fun p => ¬p.Coprime k), (1 : ℝ) :=
      sum_le_sum (fun p hp => chi.norm_le_one _)
    _ = ((S.filter (fun p => ¬p.Coprime k)).card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

theorem prime_mask_norm_le (S : Finset ℕ) {T : ℝ} {k q : ℕ}
    (hT : 0 ≤ T) (hk : 0 < k) (hkT : (k : ℝ) < T ^ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ T ≤ (p : ℝ)) (chi : DirichletCharacter ℂ q) :
    ‖∑ p ∈ S.filter (fun p => p.Coprime k), chi (p : ZMod q)‖ ≤
      ‖∑ p ∈ S, chi (p : ZMod q)‖ + 1 := by
  have hd := prime_mask_difference_le_one S hT hk hkT hS chi
  calc
    _ = ‖((∑ p ∈ S.filter (fun p => p.Coprime k), chi (p : ZMod q)) -
        ∑ p ∈ S, chi (p : ZMod q)) + ∑ p ∈ S, chi (p : ZMod q)‖ := by
      congr 1
      ring
    _ ≤ ‖(∑ p ∈ S.filter (fun p => p.Coprime k), chi (p : ZMod q)) -
        ∑ p ∈ S, chi (p : ZMod q)‖ + ‖∑ p ∈ S, chi (p : ZMod q)‖ := norm_add_le _ _
    _ ≤ 1 + ‖∑ p ∈ S, chi (p : ZMod q)‖ := add_le_add hd le_rfl
    _ = _ := add_comm _ _

def setCoefficient (S : Finset ℕ) (n : ℕ) : ℂ := if n ∈ S then 1 else 0

theorem positive_sum_setCoefficient (S : Finset ℕ) (N q : ℕ)
    (hS : S ⊆ Icc 1 N) (chi : DirichletCharacter ℂ q) :
    positiveCharacterSum (setCoefficient S) N q chi = ∑ p ∈ S, chi (p : ZMod q) := by
  rw [positiveCharacterSum_eq_sum_nat]
  have hfilter : (Icc 1 N).filter (fun n => n ∈ S) = S := by
    ext n
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  calc
    _ = ∑ p ∈ (Icc 1 N).filter (fun n => n ∈ S), chi (p : ZMod q) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      simp only [setCoefficient, ite_mul, one_mul, zero_mul]
    _ = _ := by rw [hfilter]

theorem coprimeMask_setCoefficient (S : Finset ℕ) (k : ℕ) :
    coprimeMask (setCoefficient S) k =
      setCoefficient (S.filter (fun p => p.Coprime k)) := by
  funext n
  by_cases hs : n ∈ S <;> by_cases hk : n.Coprime k <;>
    simp [coprimeMask, setCoefficient, hs, hk]

theorem multiplier_lt_prime_scale_sq {Y c : ℝ} {k : ℕ}
    (hY : 1 < Y) (hc : (39 / 100 : ℝ) ≤ c) (hk : (k : ℝ) ≤ Y ^ (1 / 2 : ℝ)) :
    (k : ℝ) < (Y ^ c) ^ 2 := by
  apply hk.trans_lt
  calc
    Y ^ (1 / 2 : ℝ) < Y ^ (c * 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hY (by linarith)
    _ = (Y ^ c) ^ 2 := by
      rw [Real.rpow_mul (by linarith : 0 ≤ Y), Real.rpow_two]

/-- Uniform in every multiplier below sqrt(Y); the only additive mask cost is one. -/
theorem boxPrime_character_masked {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ c : ℝ, (39 / 100 : ℝ) ≤ c →
      ∀ k q : ℕ, 0 < k → (k : ℝ) ≤ Y ^ (1 / 2 : ℝ) →
        0 < q → (q : ℝ) ≤ (Real.log Y) ^ B →
      ∀ chi : DirichletCharacter ℂ q, chi ≠ 1 →
      ‖∑ p ∈ (TwinH2.boxPrimes (Y ^ c)).filter (fun p => p.Coprime k),
          chi (p : ZMod q)‖ ≤ C * Y ^ c / (Real.log Y) ^ A + 1 := by
  obtain ⟨C, hC, he⟩ := TwinH2.PrimeConditions.boxPrime_character_siegelWalfisz hA hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with Y hsw hY
  intro c hc k q hk hkY hq hqB chi hchi
  have hYpos : 0 < Y := by linarith
  have hdata : ∀ p ∈ TwinH2.boxPrimes (Y ^ c), p.Prime ∧ Y ^ c ≤ (p : ℝ) := by
    intro p hp
    obtain ⟨_, hpT, hpp⟩ := mem_filter.mp hp
    exact ⟨hpp, hpT.le⟩
  calc
    _ ≤ ‖∑ p ∈ TwinH2.boxPrimes (Y ^ c), chi (p : ZMod q)‖ + 1 :=
      prime_mask_norm_le _ (Real.rpow_nonneg hYpos.le _) hk
        (multiplier_lt_prime_scale_sq hY hc hkY) hdata chi
    _ ≤ _ := add_le_add (hsw c hc q hq hqB chi hchi) le_rfl

#print axioms prime_bad_mask_card_le_one
#print axioms prime_mask_difference_le_one
#print axioms positive_sum_setCoefficient
#print axioms boxPrime_character_masked

end TwinH2.CharacterBilinear
