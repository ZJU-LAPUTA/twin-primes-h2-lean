import TwinH2BoxPassage

/-! Integrability of the explicit pure majorant on all sufficiently large shells. -/

open Real MeasureTheory Set Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

theorem measurable_shellWindow (E X : ℕ) : MeasurableSet {u : Parameters | InShellWindow E X u} := by
  have leSet (f g : Parameters → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {u | f u ≤ g u} := (isClosed_le hf hg).measurableSet
  have ltSet (f g : Parameters → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {u | f u < g u} := (isOpen_lt hf hg).measurableSet
  have hY : Continuous boxScale := by unfold boxScale; fun_prop
  exact (leSet (fun _ => 1) (fun u => u.1) continuous_const (by fun_prop)).inter
    ((leSet (fun _ => 1) (fun u => u.2.1) continuous_const (by fun_prop)).inter
    ((leSet (fun _ => 1) (fun u => u.2.2) continuous_const (by fun_prop)).inter
    ((ltSet (fun _ => (E:ℝ)) (fun u => 8*boxScale u) continuous_const (by fun_prop)).inter
    ((leSet boxScale (fun _ => (X:ℝ)+2) hY continuous_const).inter
    ((ltSet (fun u => boxScale u/2) (fun u => (2*u.1)^10) (by fun_prop) (by fun_prop)).inter
    ((ltSet (fun u => (boxScale u/2)^2) (fun u => (2*u.2.1)^5) (by fun_prop) (by fun_prop)).inter
      (leSet (fun u => u.2.1) (fun u => 2*u.2.2) (by fun_prop) (by fun_prop))))))))

/-- On the large, balanced windows all three factors and all logarithmic denominators
stay away from zero. For fixed endpoints, the majorant has compactly bounded support. -/
theorem window_integrable_of_large_scale {E X : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow E X u → 40*log 2 ≤ log (boxScale u)) :
    Integrable (windowMajorant E X (sieveMajorant K R)) boxMeasure := by
  let J := Set.Icc (2:ℝ) ((X:ℝ)+2)
  let C : Set Parameters := J ×ˢ (J ×ˢ J)
  let f (u : Parameters) := weightCap E u * boxDensity u * sieveMajorant K R u
  have hsub : {u : Parameters | InShellWindow E X u} ⊆ C := by
    intro u hw
    have hwin : InShellWindow E X u := hw
    obtain ⟨ha,hb,hc,_,hY,_,_,_⟩ := hw
    have hlog2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
    have hT := hlarge u hwin
    have htpos : 0 < log (boxScale u) := by linarith
    obtain ⟨ha',hb',hc',_⟩ := window_balanced hwin hT
    have lower (v : ℝ) (hv : 1 ≤ v) (h : (1/20:ℝ) ≤ log v/log (boxScale u)) :
        2 ≤ v := by
      apply (Real.log_le_log_iff (by norm_num : (0:ℝ)<2) (by linarith : 0<v)).mp
      linarith [(le_div_iff₀ htpos).1 h]
    have h1 : u.1 ≤ boxScale u := by
      calc u.1 = u.1*1*1 := by ring
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    have h2 : u.2.1 ≤ boxScale u := by
      calc u.2.1 = 1*u.2.1*1 := by ring
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    have h3 : u.2.2 ≤ boxScale u := by
      calc u.2.2 = 1*1*u.2.2 := by ring
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    exact ⟨⟨lower _ ha ha',h1.trans hY⟩,⟨lower _ hb hb',h2.trans hY⟩,lower _ hc hc',h3.trans hY⟩
  have hcont : ContinuousOn f C := by
    intro u hu
    obtain ⟨⟨ha,_⟩,⟨hb,_⟩,⟨hc,_⟩⟩ := hu
    have ha' : (2:ℝ) ≤ u.1 := ha
    have hb' : (2:ℝ) ≤ u.2.1 := hb
    have hc' : (2:ℝ) ≤ u.2.2 := hc
    have ha0 : 0 < u.1 := by linarith
    have hb0 : 0 < u.2.1 := by linarith
    have hc0 : 0 < u.2.2 := by linarith
    have hprod : 8 ≤ u.1*u.2.1*u.2.2 := by
      calc (8:ℝ) = 2*2*2 := by norm_num
           _ ≤ u.1*u.2.1*u.2.2 := by gcongr
    have hla : 0 < log u.1 := Real.log_pos (by linarith)
    have hlb : 0 < log u.2.1 := Real.log_pos (by linarith)
    have hlc : 0 < log u.2.2 := Real.log_pos (by linarith)
    have hlY : 0 < log (u.1*u.2.1*u.2.2) := Real.log_pos (by linarith)
    apply ContinuousAt.continuousWithinAt
    unfold f weightCap boxDensity sieveMajorant boxScale
    fun_prop (disch := positivity)
  have hcomp : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn f C boxMeasure := by
    change IntegrableOn f C ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    exact hcont.integrableOn_compact hcomp
  change Integrable (Set.indicator {u : Parameters | InShellWindow E X u} f) boxMeasure
  exact (integrable_indicator_iff (measurable_shellWindow E X)).2 (hi.mono_set hsub)

theorem eventually_integrable_window (K R : ℝ) :
    ∀ᶠ n : ℕ in atTop, Integrable
      (windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R)) boxMeasure := by
  filter_upwards [log_boundary_tendsto.eventually_ge_atTop (43*log 2)] with n hn
  apply window_integrable_of_large_scale
  intro u hw
  have hE : 0 < (boundary n : ℝ) := by unfold boundary; positivity
  obtain ⟨ha,hb,hc,hEY,_⟩ := hw
  have hY : 0 < boxScale u := by
    unfold boxScale
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hlog := Real.log_le_log hE hEY.le
  have h8 : log (8:ℝ) = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  rw [Real.log_mul (by norm_num) hY.ne',h8] at hlog
  linarith

theorem windowQuadrature_of_limit
    (hl : ∀ K R : ℝ, 0 ≤ K → 0 ≤ R →
      Tendsto (fun n : ℕ => ∫ u,
        windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R) u ∂boxMeasure)
        atTop (𝓝 ((K/2)*(∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s)*log 2))) :
    WindowQuadrature := fun K R hK hR => ⟨eventually_integrable_window K R, hl K R hK hR⟩

noncomputable def fixedBoxCoefficient : ℝ := (4/(73/128 : ℝ))*(11011/16384)+1/1000

/-- For the fixed level, a one-sided pure integral bound for the same error constant as in the
box estimate suffices. No lower limit or family of leading coefficients is required. -/
def FixedWindowBudget (R : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∫ u, windowMajorant (boundary n) (boundary (n+1))
      (sieveMajorant fixedBoxCoefficient R) u ∂boxMeasure) ≤ (49/200 : ℝ)*log 2

theorem orderedShell_of_one_window_upper {R : ℝ}
    (hb : SievedShortBoxEstimate fixedBoxCoefficient R) (hq : FixedWindowBudget R) :
    OrderedShellEstimate := by
  filter_upwards [eventual_majorant_of_short_boxes hb,
    eventually_integrable_window fixedBoxCoefficient R, hq] with n hM hi hQ
  have he : 0 < boundary n := by unfold boundary; positivity
  have hnext : boundary n ≤ boundary (n+1) := by
    unfold boundary
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)
  exact (mass_sub_le_box_integral he hnext (sieveMajorant fixedBoxCoefficient R) hM hi).trans hQ

theorem h2_of_one_window_upper {R : ℝ}
    (hb : SievedShortBoxEstimate fixedBoxCoefficient R) (hq : FixedWindowBudget R) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_ordered_shells (orderedShell_of_one_window_upper hb hq)

end TwinH2.BoxSum
