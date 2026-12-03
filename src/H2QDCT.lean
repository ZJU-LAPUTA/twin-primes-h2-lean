import H2QDomination
import H2QFaces

/-! The genuine normalized angular and radial shell integral satisfies dominated convergence. -/

open Real Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

theorem boundary_real_tendsto : Tendsto (fun n : ℕ => (boundary n : ℝ)) atTop atTop := by
  have h := Real.tendsto_exp_atTop.comp log_boundary_tendsto
  apply h.congr' (Eventually.of_forall (fun n => ?_))
  change exp (log (boundary n : ℝ)) = (boundary n : ℝ)
  apply Real.exp_log
  unfold boundary
  positivity

theorem ae_normalizedShell_tendsto (K R : ℝ) :
    ∀ᵐ p : Parameters ∂boxMeasure,
      Tendsto (fun n => normalizedShell n K R p) atTop (𝓝 (limitingShell K p)) := by
  filter_upwards [ae_offMovingFaces] with p hp
  rcases p with ⟨s,a,b⟩
  obtain ⟨hs₁,hs₂,ha,hb,hc⟩ := hp
  by_cases hs : 0 < s
  · have hstable := window_chart_eventually hs hs₁ hs₂ ha hb hc
    by_cases hi : LimitWindow s a b
    · have heq : (fun n : ℕ => normalizedIntegrand (boundary n) (log (boundary n : ℝ))
          s a b (1-a-b) K R) =ᶠ[atTop] fun n => normalizedShell n K R (s,a,b) := by
        filter_upwards [hstable] with n hn
        have hmem : (s,a,b) ∈ normalizedWindow n := hn.mpr hi
        simp only [normalizedShell,if_pos hmem]
      have h := (normalizedIntegrand_tendsto boundary_real_tendsto log_boundary_tendsto
        hs a b (1-a-b) K R).congr' heq
      simpa only [limitingShell,if_pos hi] using h
    · have heq : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] fun n => normalizedShell n K R (s,a,b) := by
        filter_upwards [hstable] with n hn
        have hmem : (s,a,b) ∉ normalizedWindow n := fun hw => hi (hn.mp hw)
        simp only [normalizedShell,if_neg hmem]
      simpa only [limitingShell,if_neg hi] using (tendsto_const_nhds (x := (0:ℝ))).congr' heq
  · have hi : ¬ LimitWindow s a b := by
      intro h
      have hs' := h.2.2.2.1
      linarith
    have heq : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] fun n => normalizedShell n K R (s,a,b) := by
      filter_upwards [eventually_normalized_support] with n hn
      have hmem : (s,a,b) ∉ normalizedWindow n := by
        intro h
        have hlow : (1/2:ℝ) ≤ s := (hn (s,a,b) h).1.1.1
        linarith
      simp only [normalizedShell,if_neg hmem]
    simpa only [limitingShell,if_neg hi] using (tendsto_const_nhds (x := (0:ℝ))).congr' heq

theorem normalizedShell_integral_tendsto {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => ∫ p, normalizedShell n K R p ∂boxMeasure)
      atTop (𝓝 (∫ p, limitingShell K p ∂boxMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (normalizedSupport.indicator (fun _ => (1+6*log 2)*(16000*K+8*R)))
  · exact Eventually.of_forall fun n => (measurable_normalizedShell n K R).aestronglyMeasurable
  · exact (eventually_normalized_dominated hK hR).mono (fun n hn => Eventually.of_forall hn)
  · exact integrable_normalized_bound _
  · exact ae_normalizedShell_tendsto K R

end TwinH2.BoxSum
