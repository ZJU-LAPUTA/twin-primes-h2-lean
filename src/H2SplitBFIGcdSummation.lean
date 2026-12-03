import H2PrincipalBudget
import H2BFISection8DMean

/-! Summation of the prices of all positive common divisors in a dyadic
cell. The threshold is chosen before the prime angle and the cell weights. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8

theorem gcd_prices_log_saving {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, ∀ T : ℕ, (T:ℝ) ≤ 2*Y → ∀ Z : ℕ → ℂ,
      (∀ t ∈ Icc 1 T, ‖Z t‖ ≤ B*Y^(1+u)/((t:ℝ)*Y^(133/100000:ℝ))) →
      ‖∑ t ∈ Icc 1 T, Z t‖ ≤ Y^(1+u)/(log Y)^j := by
  let η := (133/100000:ℝ)
  obtain hp := TwinH2.Linnik.power_gap_polynomial_log_saving (ε:=η) (K:=3*B)
    (by norm_num [η]) (by positivity) 1 j
  filter_upwards [hp,eventually_ge_atTop (exp 1),eventually_ge_atTop (2:ℝ)]
    with Y hpay hY hY2
  have hpos : 0<Y := by linarith
  have hL : 1≤log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  intro u T hT Z hZ
  by_cases h0 : T=0
  · simp [h0]
    positivity
  have ht : 0<(T:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hl := log_le_log ht hT
  rw [log_mul (by norm_num) hpos.ne'] at hl
  have hl2 := log_le_log (by norm_num : (0:ℝ)<2) hY2
  have hr : (∑ t ∈ Icc 1 T,1/(t:ℝ)) ≤ 3*log Y := by
    have h : (∑ t ∈ Icc 1 T,1/(t:ℝ)) ≤ 1+log T := by
      simpa only [one_div] using harmonic_prefix T
    linarith only [h,hl,hl2,hL]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hZ).trans
  calc
    _ = (B*Y^(1+u)/Y^η)*(∑ t ∈ Icc 1 T,1/(t:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      dsimp only [η]
      ring
    _ ≤ (B*Y^(1+u)/Y^η)*(3*log Y) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (3*B)*Y^(1+u-η)*(log Y)^1 := by rw [rpow_sub hpos]; ring
    _ ≤ _ := hpay u

end TwinH2.BFISection8

#print axioms TwinH2.BFISection8.gcd_prices_log_saving
