import H2QDomination

/-! Evaluation of the limiting normalized three-dimensional integral. -/

open Real Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

theorem limitWindow_iff_triangle (s a b : ℝ) : LimitWindow s a b ↔
    s ∈ Ioo (1:ℝ) 2 ∧ a ∈ Ioo (1/10:ℝ) (1/5) ∧ b ∈ Ioo (2/5:ℝ) ((1-a)/2) := by
  unfold LimitWindow
  simp only [mem_Ioo]
  constructor
  · rintro ⟨_,_,_,hs,ht,ha,hb,hg⟩
    exact ⟨⟨hs,ht⟩,⟨ha,by linarith⟩,hb,by linarith⟩
  · rintro ⟨⟨hs,ht⟩,⟨ha,_⟩,⟨hb,hg⟩⟩
    exact ⟨by linarith,by linarith,by linarith,hs,ht,ha,hb,by linarith⟩

theorem integral_three (F : Parameters → ℝ) (hF : Integrable F boxMeasure) :
    (∫ p, F p ∂boxMeasure) = ∫ s, ∫ a, ∫ b, F (s,a,b) := by
  change Integrable F ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)) at hF
  change (∫ p, F p ∂((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))) = _
  rw [integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with s hs
  exact integral_prod (fun q : ℝ × ℝ => F (s,q)) hs

theorem integrable_limitingShell (K : ℝ) : Integrable (limitingShell K) boxMeasure := by
  let F (p : Parameters) := (1/2:ℝ)*(K/(p.1*p.2.1*p.2.2*(1-p.2.1-p.2.2)))
  let S : Set Parameters := {p | LimitWindow p.1 p.2.1 p.2.2}
  let D : Set Parameters := {p | 1/20 ≤ p.2.1 ∧ 1/20 ≤ p.2.2 ∧ 1/20 ≤ 1-p.2.1-p.2.2}
  have hh (f : Parameters → ℝ) (hf : Continuous f) : IsClosed {p | 1/20 ≤ f p} :=
    isClosed_le continuous_const hf
  have hD : IsClosed D := (hh (fun p => p.2.1) (by fun_prop)).inter
    ((hh (fun p => p.2.2) (by fun_prop)).inter (hh (fun p => 1-p.2.1-p.2.2) (by fun_prop)))
  have hcompact := compact_normalizedSupport.inter_right hD
  have hcont : ContinuousOn F (normalizedSupport ∩ D) := by
    intro p hp
    have hs := hp.1.1.1
    obtain ⟨ha,hb,hg⟩ := hp.2
    have hs' : 0 < p.1 := by linarith
    have ha' : 0 < p.2.1 := by linarith
    have hb' : 0 < p.2.2 := by linarith
    have hg' : 0 < 1-p.2.1-p.2.2 := by linarith
    apply ContinuousAt.continuousWithinAt
    unfold F
    fun_prop (disch := positivity)
  have hsub : S ⊆ normalizedSupport ∩ D := by
    intro p hp
    obtain ⟨_,_,_,hs,ht,ha,hb,hg⟩ := hp
    exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by constructor <;> linarith⟩,
      ⟨by linarith,by linarith,by linarith⟩⟩
  have hS : MeasurableSet S := by
    have hlt (f g : Parameters → ℝ) (hf : Continuous f) (hg : Continuous g) :
        MeasurableSet {p | f p < g p} := (isOpen_lt hf hg).measurableSet
    have ht : S = {p : Parameters | p.1 ∈ Ioo (1:ℝ) 2 ∧ p.2.1 ∈ Ioo (1/10:ℝ) (1/5) ∧
        p.2.2 ∈ Ioo (2/5:ℝ) ((1-p.2.1)/2)} := by
      ext p; exact limitWindow_iff_triangle _ _ _
    rw [ht]
    exact ((by fun_prop : Measurable (fun p : Parameters => p.1)) measurableSet_Ioo).inter
      (((by fun_prop : Measurable (fun p : Parameters => p.2.1)) measurableSet_Ioo).inter
        ((hlt (fun _ => 2/5) (fun p => p.2.2) continuous_const (by fun_prop)).inter
          (hlt (fun p => p.2.2) (fun p => (1-p.2.1)/2) (by fun_prop) (by fun_prop))))
  change Integrable (S.indicator F) boxMeasure
  apply (integrable_indicator_iff hS).2
  change IntegrableOn F S ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
  exact (hcont.integrableOn_compact hcompact).mono_set hsub

theorem integral_limitingShell (K : ℝ) :
    (∫ p, limitingShell K p ∂boxMeasure) =
      (K/2)*(∫ a in (1/10:ℝ)..(1/5:ℝ), angularDensity a)*log 2 := by
  let P (s a b : ℝ) := ((K/2)/s)*(1/(a*b*(1-a-b)))
  have hp (s a b : ℝ) : (1/2:ℝ)*(K/(s*a*b*(1-a-b))) = P s a b := by
    simp [P,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  have hslice (s : ℝ) : (∫ a, ∫ b, limitingShell K (s,a,b)) =
      (Ioo (1:ℝ) 2).indicator (fun s => ∫ a in Ioo (1/10:ℝ) (1/5),
        ∫ b in Ioo (2/5:ℝ) ((1-a)/2), P s a b) s := by
    by_cases hs : s ∈ Ioo (1:ℝ) 2
    · rw [Set.indicator_of_mem hs,← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : a ∈ Ioo (1/10:ℝ) (1/5)
      · rw [Set.indicator_of_mem ha,← integral_indicator measurableSet_Ioo]
        apply integral_congr_ae
        filter_upwards with b
        by_cases hb : b ∈ Ioo (2/5:ℝ) ((1-a)/2)
        · have hi : LimitWindow s a b := (limitWindow_iff_triangle _ _ _).2 ⟨hs,ha,hb⟩
          rw [Set.indicator_of_mem hb]
          change (if LimitWindow s a b then _ else _) = _
          rw [if_pos hi]
          exact hp s a b
        · have hi : ¬ LimitWindow s a b := fun h => hb ((limitWindow_iff_triangle _ _ _).1 h).2.2
          rw [Set.indicator_of_notMem hb]
          change (if LimitWindow s a b then _ else _) = _
          rw [if_neg hi]
      · have hi (b : ℝ) : ¬ LimitWindow s a b := fun h => ha ((limitWindow_iff_triangle _ _ _).1 h).2.1
        rw [Set.indicator_of_notMem ha]
        simp only [limitingShell,hi,if_false,integral_zero]
    · have hi (a b : ℝ) : ¬ LimitWindow s a b := fun h => hs ((limitWindow_iff_triangle _ _ _).1 h).1
      rw [Set.indicator_of_notMem hs]
      simp only [limitingShell,hi,if_false,integral_zero]
  rw [integral_three _ (integrable_limitingShell K)]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo]
  calc
    _ = ∫ s in (1:ℝ)..2, ∫ a in (1/10:ℝ)..(1/5:ℝ), ∫ b in (2/5:ℝ)..((1-a)/2),
        P s a b := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s _
      dsimp only
      rw [intervalIntegral.integral_of_le (by norm_num : (1/10:ℝ) ≤ 1/5),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      dsimp only
      rw [intervalIntegral.integral_of_le (by linarith [ha.2] : (2/5:ℝ) ≤ (1-a)/2),
        integral_Ioc_eq_integral_Ioo]
    _ = _ := by simpa [P,angularDensity] using (polar_main_term (T := 1) (by norm_num) K)

end TwinH2.BoxSum
