import H2LinnikShortPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A first absolute moment for the actual nonzero dyadic Poisson kernel.
It controls the loss from removing a linear, slowly varying Fourier phase. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem fourier_linear_phase_sub_one (h : ℤ) (y : ℝ) :
    ‖fourier h (y : UnitAddCircle)-1‖ ≤ 2*π*|(h : ℝ)| * |y| := by
  rw [fourier_coe_apply]
  change ‖Complex.exp (2*(π : ℂ)*Complex.I*(h : ℂ)*(y : ℂ)/1)-1‖ ≤ _
  rw [show 2*(π : ℂ)*Complex.I*(h : ℂ)*(y : ℂ)/1 =
      Complex.I*((2*π*(h : ℝ)*y : ℝ) : ℂ) by push_cast; ring]
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] using
    (show ‖Complex.exp (Complex.I*((2*π*(h : ℝ)*y : ℝ) : ℂ))-1‖ ≤
      ‖2*π*(h : ℝ)*y‖ from Real.norm_exp_I_mul_ofReal_sub_one_le)

theorem dyadic_nonzero_first_moment :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ T : Finset ℤ,
      (∑ h ∈ T, ‖dyadicCutoffPoissonRemainder t x h‖*|(h : ℝ)|) ≤ K/t := by
  obtain ⟨C,hC,hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 3
  refine ⟨2*C,by positivity,fun t ht x T => ?_⟩
  obtain ⟨hs,hMass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hnn (h : ℤ) : 0 ≤ poissonNonzeroDecay t h := by
    by_cases hh : h=0
    · simp [hh,poissonNonzeroDecay]
    · simp only [poissonNonzeroDecay,if_neg hh]
      positivity
  have hp (h : ℤ) : ‖dyadicCutoffPoissonRemainder t x h‖*|(h : ℝ)| ≤
      (C/t)*poissonNonzeroDecay t h := by
    by_cases hh : h=0
    · simp [hh,poissonNonzeroDecay]
    simp only [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,if_neg hh,norm_mul,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,mul_one]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdecay _) ht.le)
      (abs_nonneg _)).trans
    let B := 1+|t*(h : ℝ)|
    have hB : 0 < B := by dsimp [B]; positivity
    have hi : t*|(h : ℝ)| ≤ B := by dsimp [B]; rw [abs_mul,abs_of_pos ht]; linarith
    calc
      (t*(C/B^3))*|(h : ℝ)| = (C*(t*|(h : ℝ)|))/B^3 := by ring
      _ ≤ (C*B)/B^3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi hC.le)
        (pow_nonneg hB.le _)
      _ = (C/t)*(t/B^2) := by field_simp
  calc
    _ ≤ ∑ h ∈ T, (C/t)*poissonNonzeroDecay t h := sum_le_sum fun h _ => hp h
    _ = (C/t)*∑ h ∈ T, poissonNonzeroDecay t h := (mul_sum _ _ _).symm
    _ ≤ (C/t)*2 := mul_le_mul_of_nonneg_left
      ((hs.sum_le_tsum T (fun h _ => hnn h)).trans hMass) (by positivity)
    _ = _ := by ring

/-- The selected frequencies can be any finite set, including a tuple-dependent window. -/
theorem dyadic_finite_phase_removal :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 < t → ∀ x y : ℝ, ∀ T : Finset ℤ,
      ‖(∑ h ∈ T, dyadicCutoffPoissonRemainder t x h) -
        (∑ h ∈ T, dyadicCutoffPoissonRemainder t x h * fourier h (y : UnitAddCircle))‖ ≤
        K*|y|/t := by
  obtain ⟨C,hC,hbound⟩ := dyadic_nonzero_first_moment
  refine ⟨2*π*C,by positivity,fun t ht x y T => ?_⟩
  let F := dyadicCutoffPoissonRemainder t x
  have hp (h : ℤ) : ‖F h-F h*fourier h (y : UnitAddCircle)‖ ≤
      (2*π*|y|)*(‖F h‖*|(h : ℝ)|) := by
    rw [show F h-F h*fourier h (y : UnitAddCircle) =
        F h*(1-fourier h (y : UnitAddCircle)) by ring,norm_mul,norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (fourier_linear_phase_sub_one h y) (norm_nonneg _)).trans_eq
      (by ring)
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ h ∈ T, (2*π*|y|)*(‖F h‖*|(h : ℝ)|) := sum_le_sum fun h _ => hp h
    _ = (2*π*|y|)*∑ h ∈ T, ‖F h‖*|(h : ℝ)| := (mul_sum _ _ _).symm
    _ ≤ (2*π*|y|)*(C/t) := mul_le_mul_of_nonneg_left (hbound t ht x T) (by positivity)
    _ = _ := by ring

#print axioms fourier_linear_phase_sub_one
#print axioms dyadic_nonzero_first_moment
#print axioms dyadic_finite_phase_removal
end TwinH2.Linnik
