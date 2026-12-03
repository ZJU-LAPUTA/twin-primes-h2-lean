import H2QWindow

/-! Eventual stabilization of the exact shell indicators away from their five moving faces. -/

open Real Set Filter MeasureTheory
open scoped Topology

namespace TwinH2.BoxSum

def LimitWindow (s a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1-a-b ∧ 1 < s ∧ s < 2 ∧
    1/10 < a ∧ 2/5 < b ∧ b < 1-a-b

theorem eventual_sign {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (c : ℝ)
    {v : ℝ} (hv : v ≠ 0) :
    ∀ᶠ n : ℕ in atTop, (c < T n*v ↔ 0 < v) ∧ (c ≤ T n*v ↔ 0 < v) := by
  rcases lt_or_gt_of_ne hv with h | h
  · filter_upwards [(hT.atTop_mul_const_of_neg h).eventually_lt_atBot c] with n hn
    simp [h.not_gt, hn.not_ge, hn.le.not_gt]
  · filter_upwards [(hT.atTop_mul_const h).eventually_gt_atTop c] with n hn
    simp [h,hn,hn.le]

theorem next_log_bounds {n : ℕ} (he : 2 ≤ (boundary n : ℝ)) :
    2*log (boundary n : ℝ) ≤ log ((boundary (n+1) : ℝ)+2) ∧
    log ((boundary (n+1) : ℝ)+2) ≤ 2*log (boundary n : ℝ)+log 2 := by
  have h : 0 < (boundary n : ℝ) := by linarith
  rw [boundary_succ_square, Nat.cast_pow]
  have hlo := Real.log_le_log (sq_pos_of_pos h)
    (show (boundary n : ℝ)^2 ≤ (boundary n : ℝ)^2+2 by linarith)
  have hhi := Real.log_le_log (by positivity : 0 < (boundary n : ℝ)^2+2)
    (show (boundary n : ℝ)^2+2 ≤ 2*(boundary n : ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlo
  rw [Real.log_mul (by norm_num) (sq_pos_of_pos h).ne',Real.log_pow] at hhi
  norm_num at hlo hhi
  exact ⟨hlo,by linarith⟩

/-- For each fixed positive radius off the five moving faces the exact physical indicator
eventually has its limiting value. The three fixed nonnegative face conditions require no exception. -/
theorem window_chart_eventually {s a b : ℝ} (hs : 0 < s)
    (hs₁ : s ≠ 1) (hs₂ : s ≠ 2) (ha : a ≠ 1/10) (hb : b ≠ 2/5) (hc : b ≠ 1-a-b) :
    ∀ᶠ n : ℕ in atTop,
      InShellWindow (boundary n) (boundary (n+1)) (logChart (log (boundary n : ℝ)*s) a b)
      ↔ LimitWindow s a b := by
  let T (n : ℕ) := log (boundary n : ℝ)
  let L := log (2:ℝ)
  have hT : Tendsto T atTop atTop := log_boundary_tendsto
  have hL : 0 < L := Real.log_pos (by norm_num)
  have h₁ : s-1 ≠ 0 := sub_ne_zero.mpr hs₁
  have h₂ : s-2 ≠ 0 := sub_ne_zero.mpr hs₂
  have h₃ : s*(10*a-1) ≠ 0 := mul_ne_zero hs.ne' (by intro hz; apply ha; linarith)
  have h₄ : s*(5*b-2) ≠ 0 := mul_ne_zero hs.ne' (by intro hz; apply hb; linarith)
  have h₅ : s*((1-a-b)-b) ≠ 0 := mul_ne_zero hs.ne' (sub_ne_zero.mpr hc.symm)
  filter_upwards [hT.eventually_ge_atTop L, eventual_sign hT (-3*L) h₁,
    eventual_sign hT L h₂,eventual_sign hT (-11*L) h₃,
    eventual_sign hT (-7*L) h₄,eventual_sign hT (-L) h₅] with n ht j₁ j₂ j₃ j₄ j₅
  have ht' : 0 < T n := hL.trans_le ht
  have hE : 0 < boundary n := by unfold boundary; positivity
  have he : 2 ≤ (boundary n : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by exact_mod_cast hE)).mp ht
  obtain ⟨hlow,hhigh⟩ := next_log_bounds he
  change 2*T n ≤ _ at hlow
  change _ ≤ 2*T n+L at hhigh
  have r₁ : T n < 3*L+T n*s ↔ 1 < s := by
    calc
      _ ↔ -3*L < T n*(s-1) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s-1 := j₁.1
      _ ↔ _ := sub_pos
  have r₂ : T n*s ≤ log ((boundary (n+1) : ℝ)+2) ↔ s < 2 := by
    by_cases h : s < 2
    · have hh : T n*s ≤ log ((boundary (n+1) : ℝ)+2) := by nlinarith [mul_pos ht' (sub_pos.mpr h)]
      simp [h,hh]
    · have hg : 0 < s-2 := by rcases lt_or_gt_of_ne hs₂ with h'|h' <;> linarith
      have hh := j₂.1.mpr hg
      have hbad : ¬ T n*s ≤ log ((boundary (n+1) : ℝ)+2) := by nlinarith
      simp [h,hbad]
  have r₃ : T n*s-L < 10*(L+T n*s*a) ↔ 1/10 < a := by
    calc
      _ ↔ -11*L < T n*(s*(10*a-1)) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s*(10*a-1) := j₃.1
      _ ↔ _ := by rw [mul_pos_iff_of_pos_left hs]; constructor <;> intro hh <;> linarith
  have r₄ : 2*(T n*s-L) < 5*(L+T n*s*b) ↔ 2/5 < b := by
    calc
      _ ↔ -7*L < T n*(s*(5*b-2)) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s*(5*b-2) := j₄.1
      _ ↔ _ := by rw [mul_pos_iff_of_pos_left hs]; constructor <;> intro hh <;> linarith
  have r₅ : T n*s*b ≤ L+T n*s*(1-a-b) ↔ b < 1-a-b := by
    calc
      _ ↔ -L ≤ T n*(s*((1-a-b)-b)) := by constructor <;> intro hh <;> nlinarith
      _ ↔ 0 < s*((1-a-b)-b) := j₅.2
      _ ↔ _ := by rw [mul_pos_iff_of_pos_left hs, sub_pos]
  rw [window_logChart_iff hE]
  change (0 ≤ (T n*s)*a ∧ 0 ≤ (T n*s)*b ∧ 0 ≤ (T n*s)*(1-a-b) ∧
    T n < 3*L+T n*s ∧ T n*s ≤ log ((boundary (n+1) : ℝ)+2) ∧
    T n*s-L < 10*(L+T n*s*a) ∧ 2*(T n*s-L) < 5*(L+T n*s*b) ∧
    T n*s*b ≤ L+T n*s*(1-a-b)) ↔ LimitWindow s a b
  simp only [LimitWindow,mul_nonneg_iff_of_pos_left (mul_pos ht' hs),r₁,r₂,r₃,r₄,r₅]

end TwinH2.BoxSum
