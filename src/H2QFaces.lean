import TwinH2BoxGeometry

/-! The five moving faces of the normalized shell are null for three-dimensional product measure. -/

open Set MeasureTheory Filter

namespace TwinH2.BoxSum

def OffMovingFaces (s a b : ℝ) : Prop :=
  s ≠ 1 ∧ s ≠ 2 ∧ a ≠ 1/10 ∧ b ≠ 2/5 ∧ b ≠ 1-a-b

theorem measurable_offMovingFaces {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {s a b : D → ℝ} (hs : Continuous s) (ha : Continuous a)
    (hb : Continuous b) : MeasurableSet {x | OffMovingFaces (s x) (a x) (b x)} := by
  have neSet (f g : D → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {x | f x ≠ g x} := (isClosed_eq hf hg).measurableSet.compl
  exact (neSet s (fun _ => 1) hs continuous_const).inter
    ((neSet s (fun _ => 2) hs continuous_const).inter
    ((neSet a (fun _ => 1/10) ha continuous_const).inter
    ((neSet b (fun _ => 2/5) hb continuous_const).inter
      (neSet b (fun x => 1-a x-b x) hb (by fun_prop)))))

theorem ae_offMovingFaces :
    ∀ᵐ p : Parameters ∂boxMeasure, OffMovingFaces p.1 p.2.1 p.2.2 := by
  change ∀ᵐ p : Parameters ∂(volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume),
    OffMovingFaces p.1 p.2.1 p.2.2
  apply (Measure.ae_prod_iff_ae_ae (measurable_offMovingFaces (s := fun p : Parameters => p.1)
    (a := fun p => p.2.1) (b := fun p => p.2.2) (by fun_prop) (by fun_prop) (by fun_prop))).2
  filter_upwards [volume.ae_ne (1:ℝ),volume.ae_ne (2:ℝ)] with s hs₁ hs₂
  apply (Measure.ae_prod_iff_ae_ae (measurable_offMovingFaces (s := fun _ : ℝ × ℝ => s)
    (a := fun p => p.1) (b := fun p => p.2) continuous_const (by fun_prop) (by fun_prop))).2
  filter_upwards [volume.ae_ne (1/10:ℝ)] with a ha
  filter_upwards [volume.ae_ne (2/5:ℝ),volume.ae_ne ((1-a)/2)] with b hb hc
  exact ⟨hs₁,hs₂,ha,hb,by intro heq; apply hc; linarith⟩

end TwinH2.BoxSum
