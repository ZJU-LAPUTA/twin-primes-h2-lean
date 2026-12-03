import H2QWindowLimit
import TwinH2BoxIntegrability

/-! Uniform compact support for the physical shell in normalized coordinates. -/

open Real Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

def normalizedSupport : Set Parameters :=
  Icc (1/2:ℝ) 3 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

def normalizedWindow (n : ℕ) : Set Parameters :=
  {p | InShellWindow (boundary n) (boundary (n+1))
    (logChart (log (boundary n : ℝ)*p.1) p.2.1 p.2.2)}

theorem measurableSet_normalizedWindow (n : ℕ) : MeasurableSet (normalizedWindow n) := by
  have h : Continuous (fun p : Parameters =>
    logChart (log (boundary n : ℝ)*p.1) p.2.1 p.2.2) := by unfold logChart; fun_prop
  exact h.measurable (measurable_shellWindow (boundary n) (boundary (n+1)))

theorem eventually_normalized_support :
    ∀ᶠ n : ℕ in atTop, ∀ p : Parameters, p ∈ normalizedWindow n →
      p ∈ normalizedSupport ∧ 1/20 ≤ p.2.1 ∧ 1/20 ≤ p.2.2 ∧ 1/20 ≤ 1-p.2.1-p.2.2 := by
  let L := log (2:ℝ)
  have hL : 0 < L := Real.log_pos (by norm_num)
  filter_upwards [log_boundary_tendsto.eventually_ge_atTop (80*L)] with n hn
  intro p hw
  let T := log (boundary n : ℝ)
  let s := p.1
  let a := p.2.1
  let b := p.2.2
  change 80*L ≤ T at hn
  have hT : 0 < T := by linarith
  have hE : 0 < boundary n := by unfold boundary; positivity
  have he : 2 ≤ (boundary n : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by exact_mod_cast hE)).mp (by change L ≤ T; linarith)
  have hwin : InShellWindow (boundary n) (boundary (n+1)) (logChart (T*s) a b) := hw
  have hlog := (window_logChart_iff hE (T*s) a b).1 hwin
  obtain ⟨_,_,_,hl,hh,_⟩ := hlog
  change T < 3*L+T*s at hl
  have hlarge : 40*L ≤ T*s := by linarith
  have hpos : 0 < T*s := by linarith
  have hls : 1/2 ≤ s := by
    by_contra! h
    nlinarith [mul_pos hT (sub_pos.mpr h)]
  have hup := (next_log_bounds he).2
  change _ ≤ 2*T+L at hup
  have hus : s ≤ 3 := by
    by_contra! h
    nlinarith [mul_pos hT (sub_pos.mpr h)]
  have hbc := window_balanced hwin (by rw [boxScale_logChart,Real.log_exp]; exact hlarge)
  have hd (v : ℝ) : log (exp ((T*s)*v))/log (boxScale (logChart (T*s) a b)) = v := by
    rw [boxScale_logChart,Real.log_exp,Real.log_exp]
    field_simp [hpos.ne']
  change 1/20 ≤ log (exp ((T*s)*a))/log (boxScale (logChart (T*s) a b)) ∧
    1/20 ≤ log (exp ((T*s)*b))/log (boxScale (logChart (T*s) a b)) ∧
    1/20 ≤ log (exp ((T*s)*(1-a-b)))/log (boxScale (logChart (T*s) a b)) ∧ _ at hbc
  obtain ⟨ha,hb,hg,_⟩ := hbc
  rw [hd] at ha hb hg
  change (s ∈ Icc (1/2:ℝ) 3 ∧ a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1) ∧
    1/20 ≤ a ∧ 1/20 ≤ b ∧ 1/20 ≤ 1-a-b
  exact ⟨⟨⟨hls,hus⟩,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,ha,hb,hg⟩

noncomputable def normalizedShell (n : ℕ) (K R : ℝ) (p : Parameters) : ℝ :=
  if p ∈ normalizedWindow n then normalizedIntegrand (boundary n) (log (boundary n : ℝ))
    p.1 p.2.1 p.2.2 (1-p.2.1-p.2.2) K R else 0

noncomputable def limitingShell (K : ℝ) (p : Parameters) : ℝ :=
  if LimitWindow p.1 p.2.1 p.2.2 then (1/2:ℝ)*(K/(p.1*p.2.1*p.2.2*(1-p.2.1-p.2.2))) else 0

theorem measurable_normalizedShell (n : ℕ) (K R : ℝ) : Measurable (normalizedShell n K R) := by
  unfold normalizedShell
  apply Measurable.ite (measurableSet_normalizedWindow n)
  · unfold normalizedIntegrand
    fun_prop
  · exact measurable_const

theorem compact_normalizedSupport : IsCompact normalizedSupport :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem integrable_normalized_bound (B : ℝ) :
    Integrable (normalizedSupport.indicator (fun _ : Parameters => B)) boxMeasure := by
  apply (integrable_indicator_iff compact_normalizedSupport.measurableSet).2
  change IntegrableOn (fun _ : Parameters => B) normalizedSupport
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
  exact continuousOn_const.integrableOn_compact compact_normalizedSupport

theorem eventually_normalized_dominated {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Parameters, ‖normalizedShell n K R p‖ ≤
      normalizedSupport.indicator (fun _ => (1+6*log 2)*(16000*K+8*R)) p := by
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hB : 0 ≤ (1+6*log 2)*(16000*K+8*R) := by positivity
  filter_upwards [eventually_normalized_support,
    log_boundary_tendsto.eventually_ge_atTop 1,
    log_boundary_tendsto.eventually_ge_atTop (log 2)] with n hsup hT hE
  have he : 2 ≤ (boundary n : ℝ) :=
    (Real.log_le_log_iff (by norm_num) (by unfold boundary; positivity)).mp hE
  intro p
  by_cases hw : p ∈ normalizedWindow n
  · obtain ⟨hm,ha,hb,hg⟩ := hsup p hw
    rw [normalizedShell, if_pos hw, Set.indicator_of_mem hm, Real.norm_eq_abs]
    exact normalizedIntegrand_bound he hT hm.1.1 ha hb hg hK hR
  · rw [normalizedShell, if_neg hw,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => hB) _

end TwinH2.BoxSum
