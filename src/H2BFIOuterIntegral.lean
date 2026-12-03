import H2BFIOuterWeights

/-! Merge the finite physical rows at one full gcd and both fixed signs
into one Bochner integral on the original dyadic scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open TwinH2.BFISection8

namespace TwinH2.Linnik

private theorem cutoff_integral_common {D μ T b : ℝ} (F : ℝ → ℂ)
    (hs : tsupport (separatedCutoff D μ T) ⊆ Set.Icc 0 b) :
    (∫ ξ : ℝ, separatedCutoff D μ T ξ*F ξ) =
    ∫ ξ in Set.Icc 0 b, separatedCutoff D μ T ξ*F ξ := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hx : ξ ∈ Set.Icc 0 b
  · simp [hx]
  have hz : separatedCutoff D μ T ξ=0 := by
    by_contra hn
    exact hx (hs (subset_closure hn))
  simp [hx,hz]

theorem bfi_merge_row_integrals {M μ R Q : ℝ} (hM : 4≤M) (hμ : M≤μ) (hμ' : μ≤2*M)
    (hR : 0<R) (hQ : 0<Q) (t : ℕ) (A sign : ℤ) (H J : ℕ) (U : Finset ℕ)
    (f : ℕ → ℂ) (O : Finset ShiftRow)
    (hO : ∀ x ∈ O, 0<x.p ∧ R≤(x.r : ℝ) ∧ Q/2≤((t*x.s : ℕ) : ℝ))
    (row : ShiftRow → ℂ)
    (hrow : ∀ x ∈ O, row x = ((1/(Q/(2*(t : ℝ))) : ℝ) : ℂ) * ∫ ξ : ℝ,
      separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ *
        (if bfiOuterParity t x then
          bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k else 0)) :
    (∑ x ∈ O, (x.r : ℂ)*star (f (t*x.s))*row x) =
    ((2*(t : ℝ)/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc 0 (10*M/(R*Q)),
      ∑ x ∈ O, bfiOuterWeight f t μ ξ x *
        bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k := by
  let B (x : ShiftRow) (ξ : ℝ) := bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k
  let W (x : ShiftRow) (ξ : ℝ) := bfiOuterWeight f t μ ξ x
  let I := Set.Icc 0 (10*M/(R*Q))
  have hscale : (1/(Q/(2*(t : ℝ))) : ℝ)=2*(t : ℝ)/Q := by rw [one_div,inv_div]
  have hi (x : ShiftRow) : IntegrableOn (fun ξ => W x ξ*B x ξ) I :=
    ((bfiOuterWeight_continuous f t μ x).mul
      (bfi_signed_row_continuous A H J f t Q U sign x)).continuousOn.integrableOn_Icc
  calc
    _ = ∑ x ∈ O, ((2*(t : ℝ)/Q : ℝ) : ℂ) * (∫ ξ in I, W x ξ*B x ξ) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hp,hr,hs⟩ := hO x hx
      have hcut := bfiOuterCutoff_common_support hM hμ hμ' hR hQ t x hp hr hs
      let F (ξ : ℝ) := if bfiOuterParity t x then B x ξ else 0
      have he : (x.r : ℂ)*star (f (t*x.s)) * (∫ ξ in I,
          separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ*F ξ) =
          ∫ ξ in I, W x ξ*B x ξ := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro ξ _
        by_cases ho : bfiOuterParity t x <;> simp [W,F,bfiOuterWeight,ho,mul_assoc]
      rw [hrow x hx,hscale,cutoff_integral_common F hcut]
      change _ = _ * (∫ ξ in I, W x ξ*B x ξ)
      rw [← he]
      ring
    _ = _ := by
      rw [integral_finsetSum O (fun x _ => hi x),mul_sum]

#print axioms bfi_merge_row_integrals

end TwinH2.Linnik

