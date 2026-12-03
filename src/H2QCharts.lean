import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Two iterated substitutions for the pure shell quadrature. -/

open Real MeasureTheory Set

namespace TwinH2.BoxSum

/-- All three sliding coordinates can be passed to logarithms by ordinary one-dimensional substitution. -/
theorem iterated_exp_chart (F : ℝ → ℝ → ℝ → ℝ) :
    (∫ u in Set.Ioi (1:ℝ), ∫ v in Set.Ioi (1:ℝ), ∫ w in Set.Ioi (1:ℝ), F u v w) =
    ∫ a in Set.Ioi (0:ℝ), ∫ b in Set.Ioi (0:ℝ), ∫ c in Set.Ioi (0:ℝ),
      exp (a+b+c) * F (exp a) (exp b) (exp c) := by
  have h (f : ℝ → ℝ) : (∫ u in Set.Ioi (1:ℝ), f u) =
      ∫ a in Set.Ioi (0:ℝ), exp a * f (exp a) := by
    simpa only [Real.exp_zero, smul_eq_mul] using (integral_comp_exp_Ioi f 0).symm
  simp_rw [h, ← MeasureTheory.integral_const_mul, Real.exp_add, mul_assoc]

/-- At a fixed positive log radius t, scaling the two independent log coordinates costs t². -/
theorem iterated_angular_dilation (t : ℝ) (ht : 0 < t) (F : ℝ → ℝ → ℝ) :
    (∫ u in Set.Ioi (0:ℝ), ∫ v in Set.Ioi (0:ℝ), F u v) =
    ∫ a in Set.Ioi (0:ℝ), ∫ b in Set.Ioi (0:ℝ), t^2 * F (t*a) (t*b) := by
  have scale (f : ℝ → ℝ) : (∫ u in Set.Ioi (0:ℝ), f u) =
      ∫ a in Set.Ioi (0:ℝ), t * f (t*a) := by
    rw [MeasureTheory.integral_const_mul]
    simpa only [mul_zero, smul_eq_mul] using (integral_comp_mul_left_Ioi' f 0 ht).symm
  rw [scale (fun u => ∫ v in Set.Ioi (0:ℝ), F u v)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  dsimp only
  rw [scale (F (t*a)), ← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro b _
  dsimp only
  ring

end TwinH2.BoxSum
