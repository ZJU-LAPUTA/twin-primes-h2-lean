import TwinH2BoxGeometry
import H2QCharts
import TwinH2BoxShear

/-! General three-dimensional logarithmic polar substitution used by the shell estimate. -/

open Real Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

theorem boxIntegral_eq_iterated (F : Parameters → ℝ) (hF : Integrable F boxMeasure) :
    (∫ p, F p ∂boxMeasure) = ∫ s, ∫ a, ∫ b, F (s,a,b) := by
  change Integrable F ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) at hF
  change (∫ p, F p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))) = _
  rw [integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with s hs
  exact integral_prod (fun q : ℝ × ℝ => F (s,q)) hs

/-- An integrand supported in the positive shifted octant can be integrated using three restrictions. -/
theorem localize_octant (c : ℝ) (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ s a b, ¬ (c < s ∧ c < a ∧ c < b) → F s a b = 0) :
    (∫ s, ∫ a, ∫ b, F s a b) = ∫ s in Ioi c, ∫ a in Ioi c, ∫ b in Ioi c, F s a b := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : c < s
  · rw [Set.indicator_of_mem (show s ∈ Ioi c from hs),← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with a
    by_cases ha : c < a
    · rw [Set.indicator_of_mem (show a ∈ Ioi c from ha),← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with b
      by_cases hb : c < b
      · rw [Set.indicator_of_mem (show b ∈ Ioi c from hb)]
      · rw [Set.indicator_of_notMem (show b ∉ Ioi c from hb),hF _ _ _ (by simp [hb])]
    · rw [Set.indicator_of_notMem (show a ∉ Ioi c from ha)]
      simp only [hF s a _ (by simp [ha]),integral_zero]
  · rw [Set.indicator_of_notMem (show s ∉ Ioi c from hs)]
    simp only [hF s _ _ (by simp [hs]),integral_zero]

noncomputable def logPullback (F : Parameters → ℝ) (v : Parameters) : ℝ :=
  exp (v.1+v.2.1+v.2.2)*F (exp v.1,exp v.2.1,exp v.2.2)

theorem integral_exp_pullback (F : Parameters → ℝ)
    (hF : Integrable F boxMeasure) (hG : Integrable (logPullback F) boxMeasure)
    (hsup : ∀ u : Parameters, ¬(1 < u.1 ∧ 1 < u.2.1 ∧ 1 < u.2.2) → F u = 0) :
    (∫ u, F u ∂boxMeasure) = ∫ v, logPullback F v ∂boxMeasure := by
  have hlog (s a b : ℝ) (h : ¬(0<s ∧ 0<a ∧ 0<b)) : logPullback F (s,a,b) = 0 := by
    have hs : ¬(1 < exp s ∧ 1 < exp a ∧ 1 < exp b) := by
      simpa only [← Real.exp_zero, Real.exp_lt_exp] using h
    simp only [logPullback, hsup (exp s,exp a,exp b) hs,mul_zero]
  rw [boxIntegral_eq_iterated F hF,boxIntegral_eq_iterated (logPullback F) hG,
    localize_octant 1 (fun s a b => F (s,a,b)) (fun s a b h => hsup (s,a,b) h),
    localize_octant 0 (fun s a b => logPullback F (s,a,b)) hlog]
  exact iterated_exp_chart (fun s a b => F (s,a,b))

theorem real_integral_dilation {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) :
    (∫ x, f x) = ∫ y, |c| * f (c*y) := by
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_inv,
    ← mul_assoc,mul_inv_cancel₀ (abs_ne_zero.mpr hc),one_mul]

theorem real_integral_two_dilations {t : ℝ} (ht : t ≠ 0) (F : ℝ → ℝ → ℝ) :
    (∫ x, ∫ y, F x y) = ∫ a, ∫ b, t^2 * F (t*a) (t*b) := by
  rw [real_integral_dilation ht (fun x => ∫ y, F x y)]
  apply integral_congr_ae
  filter_upwards with a
  rw [real_integral_dilation ht (F (t*a)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← mul_assoc,←sq,sq_abs]

theorem integral_log_polar (T : ℝ) (hT : 0 < T) (H : Parameters → ℝ)
    (hH : Integrable H boxMeasure) :
    (∫ v, H v ∂boxMeasure) =
      ∫ s, ∫ a, ∫ b, T^3*s^2*H (T*s*a,T*s*b,T*s*(1-a-b)) := by
  let J (v : Parameters) := H (v.2.1,v.2.2,v.1-(v.2.1+v.2.2))
  have hJ : Integrable J boxMeasure :=
    ((radialShear_measurePreserving.symm radialShear).integrable_comp_emb
      radialShear.symm.measurableEmbedding).2 hH
  calc
    _ = ∫ w, J w ∂boxMeasure := integral_radial_shear H
    _ = ∫ t, ∫ x, ∫ y, H (x,y,t-(x+y)) := boxIntegral_eq_iterated J hJ
    _ = ∫ t, ∫ a, ∫ b, t^2*H (t*a,t*b,t*(1-a-b)) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0:ℝ)] with t ht
      rw [real_integral_two_dilations ht (fun x y => H (x,y,t-(x+y)))]
      apply integral_congr_ae
      filter_upwards with a
      apply integral_congr_ae
      filter_upwards with b
      rw [show t-(t*a+t*b) = t*(1-a-b) by ring]
    _ = _ := by
      rw [real_integral_dilation hT.ne' (fun t => ∫ a, ∫ b, t^2*H (t*a,t*b,t*(1-a-b)))]
      apply integral_congr_ae
      filter_upwards with s
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with a
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with b
      rw [abs_of_pos hT,← mul_assoc]
      congr 1
      ring

end TwinH2.BoxSum
