import TwinH2BoxGeometry
import Mathlib.MeasureTheory.Group.Prod

/-! The radial sum of the three logarithms is a measure-preserving shear and coordinate permutation. -/

open Real MeasureTheory

namespace TwinH2.BoxSum

/-- From (h₁,h₂,h₃) to (h₁+h₂+h₃,h₁,h₂). -/
noncomputable def radialShear : Parameters ≃ᵐ Parameters where
  toFun v := (v.2.2+(v.1+v.2.1),v.1,v.2.1)
  invFun v := (v.2.1,v.2.2,v.1-(v.2.1+v.2.2))
  left_inv := by rintro ⟨x,y,z⟩; dsimp; simp
  right_inv := by rintro ⟨s,x,y⟩; dsimp; simp
  measurable_toFun := by
    change Measurable (fun v : Parameters => (v.2.2+(v.1+v.2.1),v.1,v.2.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun v : Parameters => (v.2.1,v.2.2,v.1-(v.2.1+v.2.2)))
    fun_prop

theorem radialShear_measurePreserving : MeasurePreserving radialShear boxMeasure boxMeasure := by
  let μ := (volume : Measure ℝ)
  let pairMeasure := μ.prod μ
  let h₀ := measurePreserving_prodAssoc μ μ μ
  have h₁ : MeasurePreserving
      (fun v : (ℝ × ℝ) × ℝ => (v.1,v.2+(v.1.1+v.1.2))) (pairMeasure.prod μ) (pairMeasure.prod μ) := by
    apply (MeasurePreserving.id pairMeasure).skew_product (g := fun (x : ℝ × ℝ) y => y+(x.1+x.2))
    · change Measurable (fun v : (ℝ × ℝ) × ℝ => v.2+(v.1.1+v.1.2))
      fun_prop
    · exact Filter.Eventually.of_forall (fun x => (measurePreserving_add_right μ (x.1+x.2)).map_eq)
  have h₂ : MeasurePreserving Prod.swap (pairMeasure.prod μ) (μ.prod pairMeasure) := Measure.measurePreserving_swap
  exact h₂.comp (h₁.comp (h₀.symm MeasurableEquiv.prodAssoc))

/-- The full product integral may be parameterized by the log-radius and the first two logs,
with coefficient one before scaling those two coordinates. -/
theorem integral_radial_shear (F : Parameters → ℝ) :
    (∫ v, F v ∂boxMeasure) =
      ∫ w, F (w.2.1,w.2.2,w.1-(w.2.1+w.2.2)) ∂boxMeasure := by
  have h := radialShear_measurePreserving.symm radialShear
  exact (h.integral_comp' F).symm

end TwinH2.BoxSum
