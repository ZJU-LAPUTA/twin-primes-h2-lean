import H2BFISignedPhysicalRow
import H2BFIMaskedNaturalGrid
import H2BFIOuterExtend

/-! Exact conversion of one original signed CRT row to the zero-extended BFI atom. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical FourierTransform
open TwinH2.BFISection8

namespace TwinH2.Linnik

theorem bfiSignedPhysicalRow_integral_of_atom (D U : Finset ℕ) {t H J : ℕ} (ht : 0<t)
    {μ Q : ℝ} (hμ : 0<μ) (hQ : 0<Q) (hU : U ⊆ Icc 1 J) (f : ℕ → ℂ)
    (forward positiveFrequency : Bool) (x : ShiftRow) (hr : 0<x.r) (hs : 0<x.s)
    (hp : 0<x.p) (hpd : x.p.Coprime x.d)
    (hmask : ∀ j ∈ U, ∀ h ∈ Icc 1 H,
      (if x.r*(t*j) ∈ D ∧ x.r*(t*x.s) ∈ D ∧ (t*j).gcd (t*x.s)=t ∧
          crtCompatible (x.r*(t*j)) (x.r*(t*x.s)) x.p x.d then
        separatedInversePhase x.p x.d j ((t*x.s)/t) (((x.d : ℤ)-x.p)/((x.r*t : ℕ) : ℤ))
          (rowSign positiveFrequency*(h : ℤ)) else 0) =
      (if bfiOuterParity t x then if j.Coprime 2 then
        atom (signedAtomParameter forward positiveFrequency) (x.p*x.s) x.d x.k (h,j) else 0 else 0)) :
    bfiSignedPhysicalRow D U t H μ f positiveFrequency x =
      ((1/(Q/(2*(t : ℝ))) : ℝ) : ℂ) * ∫ ξ : ℝ,
        separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ *
        (if bfiOuterParity t x then bfiRowValue (signedAtomParameter forward positiveFrequency) H J
          (bfiColumnAlpha f t Q U (rowSign positiveFrequency) ξ) (x.p*x.s) x.d x.k else 0) := by
  have hi : Function.Injective (fun h : ℕ => rowSign positiveFrequency*(h : ℤ)) := by
    intro a b he
    have hz : rowSign positiveFrequency ≠ 0 := by cases positiveFrequency <;> decide
    exact_mod_cast mul_left_cancel₀ hz he
  unfold bfiSignedPhysicalRow
  rw [masked_natural_gcd_grid hr ht hs hp hpd hμ (show 0<Q/(2*(t : ℝ)) by positivity)
    D U H f (fun j hj => (mem_Icc.mp (hU hj)).1) _ hi]
  apply congrArg (fun z : ℂ => ((1/(Q/(2*(t : ℝ))) : ℝ) : ℂ)*z)
  apply integral_congr_ae
  filter_upwards with ξ
  apply congrArg (fun z : ℂ => separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ*z)
  rw [← bfi_extend_odd_columns f t Q ξ U (rowSign positiveFrequency)
    (signedAtomParameter forward positiveFrequency) H J hU x]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro h hh
  rw [hmask j hj h hh]

#print axioms bfiSignedPhysicalRow_integral_of_atom

end TwinH2.Linnik

