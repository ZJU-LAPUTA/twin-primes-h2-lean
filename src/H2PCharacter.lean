import H2PAllModuli
import BombieriVinogradov.Helpers.DirichletCharacter.CompletePeriod
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
Uniform nonprincipal character sums over arbitrary subintervals of a dyadic
prime interval. The conductor may grow as any fixed power of log T.
This is derived from the already checked residue-class prime estimate.
-/

open Filter Finset
open scoped BigOperators

namespace TwinH2.PrimeConditions

theorem character_residue_expansion (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    (∑ p ∈ s, χ (p : ZMod q)) =
      ∑ r ∈ range q, χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ) := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  have hz : (∑ r ∈ range q, χ (r : ZMod q)) = 0 :=
    BombieriVinogradov.sum_character_range_modulus_eq_zero χ hχ
  have he (p : ℕ) :
      (∑ r ∈ range q, χ (r : ZMod q) *
        (classDefect q r p : ℂ)) = χ (p : ZMod q) := by
    have hi :
        (∑ r ∈ range q, χ (r : ZMod q) *
          (if p % q = r % q then (1 : ℂ) else 0)) = χ (p : ZMod q) := by
      calc
        _ = ∑ r ∈ range q, if r = p % q then χ (r : ZMod q) else 0 := by
          apply sum_congr rfl
          intro r hr
          have hrmod : r % q = r := Nat.mod_eq_of_lt (mem_range.mp hr)
          rw [hrmod]
          by_cases hp : r = p % q
          · simp [hp]
          · simp [hp, Ne.symm hp]
        _ = χ ((p % q : ℕ) : ZMod q) := by
          simp [Nat.mod_lt _ hq]
        _ = χ (p : ZMod q) := by simp
    simp only [classDefect, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_natCast, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, hi, ← sum_mul, hz, zero_mul, sub_zero]
  calc
    _ = ∑ p ∈ s, ∑ r ∈ range q,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := by
      apply sum_congr rfl
      intro p _
      exact (he p).symm
    _ = ∑ r ∈ range q, ∑ p ∈ s,
        χ (r : ZMod q) * (classDefect q r p : ℂ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [mul_sum]

theorem character_norm_le_residue_bound (s : Finset ℕ) {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : ℝ} (hK : 0 ≤ K)
    (hres : ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ s, (classDefect q r p : ℂ)‖ ≤ K) :
    ‖∑ p ∈ s, χ (p : ZMod q)‖ ≤ (q : ℝ)*K := by
  classical
  rw [character_residue_expansion s hq χ hχ]
  calc
    _ ≤ ∑ r ∈ range q, ‖χ (r : ZMod q) *
        ∑ p ∈ s, (classDefect q r p : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ range q, K := by
      apply sum_le_sum
      intro r _
      by_cases hr : r.Coprime q
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
          (by simpa only [one_mul] using hres r hr)
      · have hzero : χ (r : ZMod q) = 0 :=
          χ.map_nonunit (fun hu => hr ((ZMod.isUnit_iff_coprime r q).mp hu))
        simpa only [hzero, zero_mul, norm_zero] using hK
    _ = _ := by simp

/-- Uniform prime character SW, including an auxiliary coprimality mask. -/
theorem prime_character_siegelWalfisz_auxiliary (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → (q : ℝ) ≤ (Real.log T)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          χ (p : ZMod q)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,he⟩ := prime_interval_siegelWalfisz_complex (A+B)
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_ge_atTop (3:ℝ)] with T hT hT3
  intro u v hTu huv hvT q d hq hd hqB χ hχ
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hA : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlog _
  have hB : 0 < (Real.log T)^B := Real.rpow_pos_of_pos hlog _
  have hK : 0 ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B) := by positivity
  calc
    _ ≤ (q : ℝ) * (C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B)) :=
      character_norm_le_residue_bound _ hq χ hχ hK
        (fun r hr => hT u v hTu huv hvT q d hq hd r hr)
    _ ≤ (Real.log T)^B *
        (C*T*(d.divisors.card : ℝ)/(Real.log T)^(A+B)) :=
      mul_le_mul_of_nonneg_right hqB hK
    _ = _ := by
      rw [Real.rpow_add hlog]
      field_simp

/-- The unmasked form used on the largest prime factor in a dyadic box. -/
theorem prime_character_siegelWalfisz (A B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log T)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ shortPrimeInterval u v, χ (p : ZMod q)‖ ≤
        C*T/(Real.log T)^A := by
  obtain ⟨C,hC,he⟩ := prime_character_siegelWalfisz_auxiliary A B
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with T hT
  intro u v hTu huv hvT q hq hqB χ hχ
  simpa using hT u v hTu huv hvT q 1 hq (by norm_num) hqB χ hχ

#print axioms character_residue_expansion
#print axioms character_norm_le_residue_bound
#print axioms prime_character_siegelWalfisz_auxiliary
#print axioms prime_character_siegelWalfisz
#check prime_character_siegelWalfisz

end TwinH2.PrimeConditions
