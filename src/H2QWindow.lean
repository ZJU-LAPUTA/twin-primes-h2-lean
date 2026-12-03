import TwinH2BoxPassage

/-! Exact support of the normalized shell indicator in radial and angular coordinates. -/

open MeasureTheory Real Set Filter
open scoped Topology

namespace TwinH2.BoxSum

noncomputable def logChart (t a b : ℝ) : Parameters :=
  (exp (t*a), exp (t*b), exp (t*(1-a-b)))

theorem boxScale_logChart (t a b : ℝ) : boxScale (logChart t a b) = exp t := by
  unfold boxScale logChart
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- These eight inequalities specify exactly the physical shell at every positive lower endpoint. -/
def LogWindow (E X : ℕ) (t a b : ℝ) : Prop :=
  0 ≤ t*a ∧ 0 ≤ t*b ∧ 0 ≤ t*(1-a-b) ∧
  log (E:ℝ) < 3*log 2+t ∧ t ≤ log ((X:ℝ)+2) ∧
  t-log 2 < 10*(log 2+t*a) ∧
  2*(t-log 2) < 5*(log 2+t*b) ∧ t*b ≤ log 2+t*(1-a-b)

theorem window_logChart_iff {E X : ℕ} (hE : 0 < E) (t a b : ℝ) :
    InShellWindow E X (logChart t a b) ↔ LogWindow E X t a b := by
  have he : 0 < (E:ℝ) := by exact_mod_cast hE
  have hx : 0 < (X:ℝ)+2 := by positivity
  have h8 : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  have hr : ((E:ℝ) < 8*exp t) ↔ log (E:ℝ) < 3*log 2+t := by
    rw [← Real.log_lt_log_iff he (by positivity : 0 < 8*exp t),
      Real.log_mul (by norm_num) (Real.exp_pos t).ne', h8, Real.log_exp]
  have hx' : exp t ≤ (X:ℝ)+2 ↔ t ≤ log ((X:ℝ)+2) := by
    rw [← Real.log_le_log_iff (Real.exp_pos t) hx,Real.log_exp]
  have h₁ : exp t/2 < (2*exp (t*a))^10 ↔ t-log 2 < 10*(log 2+t*a) := by
    rw [← Real.log_lt_log_iff (by positivity : 0 < exp t/2)
      (by positivity : 0 < (2*exp (t*a))^10), Real.log_div (Real.exp_pos t).ne' (by norm_num),
      Real.log_pow, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    norm_num
  have h₂ : (exp t/2)^2 < (2*exp (t*b))^5 ↔
      2*(t-log 2) < 5*(log 2+t*b) := by
    rw [← Real.log_lt_log_iff (by positivity : 0 < (exp t/2)^2)
      (by positivity : 0 < (2*exp (t*b))^5), Real.log_pow, Real.log_pow,
      Real.log_div (Real.exp_pos t).ne' (by norm_num),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    norm_num
  have h₃ : exp (t*b) ≤ 2*exp (t*(1-a-b)) ↔ t*b ≤ log 2+t*(1-a-b) := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity : 0 < 2*exp (t*(1-a-b))),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  have hon (z : ℝ) : 1 ≤ exp z ↔ 0 ≤ z := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp (x := 0) (y := z))
  unfold InShellWindow LogWindow
  rw [boxScale_logChart]
  change (1 ≤ exp (t*a) ∧ 1 ≤ exp (t*b) ∧ 1 ≤ exp (t*(1-a-b)) ∧
      (E:ℝ) < 8*exp t ∧ exp t ≤ (X:ℝ)+2 ∧ exp t/2 < (2*exp (t*a))^10 ∧
      (exp t/2)^2 < (2*exp (t*b))^5 ∧ exp (t*b) ≤ 2*exp (t*(1-a-b))) ↔ _
  rw [hon,hon,hon,hr,hx',h₁,h₂,h₃]

/-- At each positive normalized radius the additive sixth-logarithm remainder vanishes.
This statement does not require any angular nonvanishing assumption. -/
theorem normalizedIntegrand_tendsto {E T : ℕ → ℝ}
    (hE : Tendsto E atTop atTop) (hT : Tendsto T atTop atTop)
    {s : ℝ} (hs : 0 < s) (a b g K R : ℝ) :
    Tendsto (fun n => normalizedIntegrand (E n) (T n) s a b g K R)
      atTop (𝓝 ((1/2:ℝ)*(K/(s*a*b*g)))) := by
  have h₁ : Tendsto (fun n => (2:ℝ)/E n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hE
  have h₂ : Tendsto (fun n => 3*log (2:ℝ)/(T n*s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hT.atTop_mul_const hs)
  have h₃ : Tendsto (fun n => R/((T n)^2*s^3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hT).atTop_mul_const
      (pow_pos hs 3))
  simpa [normalizedIntegrand] using
    (((tendsto_const_nhds (x := (1:ℝ))).add h₁).div_const 2 |>.mul
      ((tendsto_const_nhds (x := (1:ℝ))).add h₂) |>.mul
      ((tendsto_const_nhds (x := K/(s*a*b*g))).add h₃))

end TwinH2.BoxSum
