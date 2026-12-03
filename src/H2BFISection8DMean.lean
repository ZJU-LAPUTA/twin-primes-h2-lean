import H2BFISection8Definitions
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Sharp first moments on the free d-axis of the reverse completion. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8

theorem harmonic_prefix (D : ℕ) :
    ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ ≤ 1+Real.log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simpa only [Rat.cast_inv,Rat.cast_natCast] using h

theorem d_axis_means (D t : ℕ) (hD : 0 < D) (ht : t ≠ 0) :
    (∑ d ∈ Icc 1 D, √(d.gcd t : ℝ)*√(d : ℝ)) ≤ D*√(D : ℝ)*t.divisors.card ∧
    (∑ d ∈ Icc 1 D, √(d.gcd t : ℝ)/√(d : ℝ)) ≤
      √(D : ℝ)*t.divisors.card*(1+Real.log D) := by
  let τ : ℝ := t.divisors.card
  let L := 1+Real.log D
  have hτ : 1 ≤ τ := by
    dsimp [τ]
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,ht⟩⟩
  have hL : 1 ≤ L := by
    dsimp [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)]
  have hmean : (∑ d ∈ Icc 1 D, (d.gcd t : ℝ)) ≤ D*τ := by
    simpa only [show Icc 1 D = Ioc 0 D by ext u; simp only [mem_Icc,mem_Ioc]; omega]
      using TwinH2.ReciprocalWeil.gcd_mean_Ioc ht D
  constructor
  · calc
      _ ≤ ∑ d ∈ Icc 1 D, (d.gcd t : ℝ)*√(D : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul (TwinH2.ReciprocalWeil.sqrt_nat_le_self _)
          (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp hd).2))
          (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = (∑ d ∈ Icc 1 D, (d.gcd t : ℝ))*√(D : ℝ) := (sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right hmean (Real.sqrt_nonneg _)).trans_eq (by dsimp [τ]; ring)
  · have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 D) (fun d => √(d.gcd t : ℝ))
        (fun d => (√(d : ℝ))⁻¹)
    simp only [Real.sq_sqrt (Nat.cast_nonneg _),inv_pow,← div_eq_mul_inv] at hcs
    apply le_of_sq_le_sq _ (by positivity)
    apply hcs.trans
    apply (mul_le_mul hmean (harmonic_prefix D) (sum_nonneg (fun _ _ => by positivity))
      (show 0 ≤ (D : ℝ)*τ by dsimp [τ]; positivity)).trans
    have hp := one_le_mul_of_one_le_of_one_le hτ hL
    have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity : 0 ≤ τ*L) hp)
      (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
    calc
      _ = (D : ℝ)*(τ*L) := by dsimp [L]; ring
      _ ≤ (D : ℝ)*((τ*L)*(τ*L)) := hmul
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp [τ,L]; ring

#print axioms harmonic_prefix
#print axioms d_axis_means
end TwinH2.BFISection8
