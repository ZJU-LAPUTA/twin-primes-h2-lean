import TwinH2LinearSieve

/-! Compatibility copy of the existing asymptotic lemmas: the pinned Mathlib
places isLittleO_log_rpow_rpow_atTop in the root namespace. No mathematical
statement or hypothesis has been changed. -/

open Filter Finset Real
open scoped Topology BigOperators

namespace TwinH2

/-- The error incurred by replacing the coprime box mass by the total mass is
smaller than any prescribed negative power of log Y, relative to the box mass. -/
theorem coprime_loss_log_saving {η θ ε : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      let D := ⌊Y^θ⌋₊
      ((Nat.log 2 D : ℝ) + 1) * (1 + log (D:ℝ)) * (3 / Y^η) ≤ ε / (log Y)^A := by
  let K : ℝ := 1/log 2 + 1
  have hL2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 < ε/(6*K) := by positivity
  have hs := (isLittleO_log_rpow_rpow_atTop ((A+2:ℕ):ℝ) hη).bound hδ
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with Y hsmall hlog hY1
  dsimp only
  let D := ⌊Y^θ⌋₊
  have hY0 := zero_lt_one.trans_le hY1
  have hYη := Real.rpow_pos_of_pos hY0 η
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hY1 hθ)
  have hDle : (D:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le θ)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hY1 hθ')
  have hlogD := Real.log_le_log (by exact_mod_cast hD1 : 0 < (D:ℝ)) hDle
  have hKbound : (Nat.log 2 D : ℝ) + 1 ≤ K * log Y := by
    have hn := Real.natLog_le_logb D 2
    rw [Real.logb] at hn
    have hd := div_le_div_of_nonneg_right hlogD hL2.le
    calc
      _ ≤ log Y / log 2 + 1 := by linarith [hn.trans hd]
      _ ≤ log Y / log 2 + log Y := by linarith
      _ = _ := by dsimp [K]; ring
  have h1 : 0 ≤ 1 + log (D:ℝ) := by positivity
  have hlog0 : 0 < log Y := zero_lt_one.trans_le hlog
  have hlog' : 1 + log (D:ℝ) ≤ 2 * log Y := by linarith
  have hs' : (log Y)^(A+2) ≤ ε/(6*K)*Y^η := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0.le _),
      abs_of_nonneg hYη.le] using hsmall
  calc
    _ ≤ (K*log Y)*(2*log Y)*(3/Y^η) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hKbound hlog' h1 (mul_nonneg hK.le hlog0.le)) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hlog0 A)).mpr
      calc
        _ = (6*K*(log Y)^(A+2))/Y^η := by rw [pow_add, pow_two]; ring
        _ ≤ ε := by
          apply (div_le_iff₀ hYη).mpr
          calc
            _ ≤ 6*K*(ε/(6*K)*Y^η) := mul_le_mul_of_nonneg_left hs' (by positivity)
            _ = _ := by field_simp

/-- The upper linear-sieve coefficient, including a fixed perturbation of F(2), in
exact box units. The hypothesis is precisely the one-dimensional Mertens limit. -/
theorem linear_box_main_limit {θ C γ : ℝ} (hθ : 0 < θ) (δ : ℝ) (V : ℝ → ℝ)
    (hV : Tendsto (fun z => V z * log z) atTop (𝓝 (2*C*Real.exp (-γ)))) :
    Tendsto (fun Y : ℝ => V (Real.sqrt (Y^θ))*(Real.exp γ+δ)*log Y) atTop
      (𝓝 ((4*C/θ)*(1 + Real.exp (-γ)*δ))) := by
  have ht : Tendsto (fun Y : ℝ => Real.sqrt (Y^θ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp (tendsto_rpow_atTop hθ)
  have h := (hV.comp ht).mul_const ((2/θ)*(Real.exp γ+δ))
  have hval : (2*C*Real.exp (-γ))*((2/θ)*(Real.exp γ+δ)) =
      4*C/θ * (1+Real.exp (-γ)*δ) := by
    rw [Real.exp_neg]
    field_simp [hθ.ne', (Real.exp_pos γ).ne']
    <;> ring
  rw [hval] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Y hY
  change (V (Real.sqrt (Y^θ)) * log (Real.sqrt (Y^θ))) * _ = _
  rw [Real.log_sqrt (Real.rpow_nonneg hY.le _), Real.log_rpow hY]
  field_simp [hθ.ne']
  <;> ring

end TwinH2

