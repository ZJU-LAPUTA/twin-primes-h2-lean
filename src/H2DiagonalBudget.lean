import H2LevelAt
import H2QErrorBudget

/-! Uniform payment of the finite-period diagonal bound. This module proves
only the numerical/asymptotic payment after the finite energy inequality.
No off-diagonal or distribution assumption is hidden in these statements. -/

open Filter Real
open scoped Topology

namespace TwinH2.Linnik

theorem power_gap_log_saving {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) (k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ,
      K * Y^(1+a-ε) * log Y ≤ Y^(1+a)/(log Y)^k := by
  have hK1 : 0 < K+1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop ((k+1:ℕ):ℝ) hε).bound
    (by positivity : (0:ℝ) < 1/(K+1))
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with Y hh hY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := Real.log_pos hY1
  have hh' : (log Y)^(k+1) ≤ (1/(K+1))*Y^ε := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hY0.le ε)] using hh
  have hfrac : K*(1/(K+1)) ≤ 1 := by
    rw [mul_one_div]
    exact (div_le_one hK1).mpr (by linarith)
  have hp : K*(log Y)^(k+1) ≤ Y^ε := by
    calc
      _ ≤ K*((1/(K+1))*Y^ε) := mul_le_mul_of_nonneg_left hh' hK
      _ = (K*(1/(K+1)))*Y^ε := by ring
      _ ≤ 1*Y^ε := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hY0.le _)
      _ = _ := one_mul _
  intro a
  apply (le_div_iff₀ (pow_pos hL0 k)).mpr
  calc
    _ = Y^(1+a-ε) * (K*(log Y)^(k+1)) := by rw [pow_succ]; ring
    _ ≤ Y^(1+a-ε)*Y^ε := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hY0.le _)
    _ = Y^(1+a) := by
      rw [← Real.rpow_add hY0]
      congr 1
      ring

theorem diagonal_expression_le_power {Y a θ : ℝ}
    (hY : Real.exp 1 ≤ Y) (ha0 : 9/100 ≤ a) (ha1 : a ≤ 21/100)
    (hθ0 : 499/1000 ≤ θ) (hθ1 : θ ≤ 79/100) :
    (2*Y^a) *
      ((4*Y^(1-a))*Y^(a-1/1000)*(1+log (Y^(θ-a+1/1000))) +
        (Y^(a-1/1000))^2*Y^(θ-a+1/1000)) ≤
      18*Y^(1+a-1/1000)*log Y := by
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hLS : log (Y^(θ-a+1/1000)) ≤ log Y := by
    rw [Real.log_rpow hY0]
    have hs : θ-a+1/1000 ≤ 1 := by linarith
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ log Y)
  have hplus : 1+log (Y^(θ-a+1/1000)) ≤ 2*log Y := by linarith
  have hp1 : Y^a*Y^(1-a)*Y^(a-1/1000) = Y^(1+a-1/1000) := by
    rw [← Real.rpow_add hY0,← Real.rpow_add hY0]
    congr 1
    ring
  have hp2 : ((Y^a*Y^(a-1/1000))*Y^(a-1/1000))*Y^(θ-a+1/1000) =
      Y^(θ+2*a-1/1000) := by
    rw [← Real.rpow_add hY0,← Real.rpow_add hY0,← Real.rpow_add hY0]
    congr 1
    ring
  have hp2le : Y^(θ+2*a-1/1000) ≤ Y^(1+a-1/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hZ : 0 ≤ Y^(1+a-1/1000) := Real.rpow_nonneg hY0.le _
  calc
    _ = 8*(Y^a*Y^(1-a)*Y^(a-1/1000))*(1+log (Y^(θ-a+1/1000))) +
        2*(((Y^a*Y^(a-1/1000))*Y^(a-1/1000))*Y^(θ-a+1/1000)) := by ring
    _ = 8*Y^(1+a-1/1000)*(1+log (Y^(θ-a+1/1000))) +
        2*Y^(θ+2*a-1/1000) := by rw [hp1,hp2]
    _ ≤ 8*Y^(1+a-1/1000)*(2*log Y) + 2*Y^(1+a-1/1000) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hplus (by positivity))
        (mul_le_mul_of_nonneg_left hp2le (by norm_num))
    _ ≤ _ := by nlinarith [mul_nonneg hZ (sub_nonneg.mpr hL)]

theorem diagonal_expression_log_sixtytwo {θ : ℝ}
    (hθ0 : 499/1000 ≤ θ) (hθ1 : θ ≤ 79/100) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ, 9/100 ≤ a → a ≤ 21/100 →
      (2*Y^a) *
        ((4*Y^(1-a))*Y^(a-1/1000)*(1+log (Y^(θ-a+1/1000))) +
          (Y^(a-1/1000))^2*Y^(θ-a+1/1000)) ≤
        Y^(1+a)/(log Y)^62 := by
  have he := power_gap_log_saving (ε := 1/1000) (K := 18)
    (by norm_num) (by norm_num) 62
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a ha0 ha1
  exact (diagonal_expression_le_power hY ha0 ha1 hθ0 hθ1).trans (hpay a)

#print axioms power_gap_log_saving
#print axioms diagonal_expression_log_sixtytwo

end TwinH2.Linnik
