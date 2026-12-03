import H2LinnikModeSums

/-! The genuine complex weights of the common-modulus sum on finite boxes.
The real projection is taken in the same place as the smooth correlation. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik

abbrev BoxKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ

def bfiCellSum (P U V : Finset ℕ) (F : BoxKernel) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n

theorem bfiCellSum_sub (P U V : Finset ℕ) (F G : BoxKernel) :
    bfiCellSum P U V F - bfiCellSum P U V G =
      bfiCellSum P U V (fun r i j p n => F r i j p n-G r i j p n) := by
  simp only [bfiCellSum,sum_sub_distrib]

/-- The original correlation has a real value at each prime pair, multiplied
by a complex modulus coefficient. Both orders of the conjugations are kept. -/
theorem bfiCell_real_projection (P U V : Finset ℕ) (W F : BoxKernel) :
    2*(bfiCellSum P U V (fun r i j p n => W r i j p n*((F r i j p n).re:ℂ))).re =
    (bfiCellSum P U V (fun r i j p n => W r i j p n*F r i j p n)).re +
    (bfiCellSum P U V (fun r i j p n => star (W r i j p n)*F r i j p n)).re := by
  have h (w z : ℂ) : 2*(w*(z.re:ℂ)).re=(w*z).re+(star w*z).re := by
    simp [Complex.mul_re]
    ring
  simp only [bfiCellSum,Complex.re_sum,mul_sum,h,sum_add_distrib]

theorem commonWeightedPairSum_eq_bfiCells (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g keep F =
      bfiCellSum P (Icc 1 S) (Icc 1 R) (fun r i j p n =>
        (if r*i ∈ D ∧ r*j ∈ D ∧ keep r i j then (r:ℂ)*(g i*star (g j)) else 0)*
        (F (r*i) (r*j) p n:ℂ)) := by
  unfold bfiCellSum commonWeightedPairSum
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : r*i ∈ D ∧ r*j ∈ D ∧ keep r i j
  · simp only [if_pos h,mul_sum]
  · simp only [if_neg h,zero_mul,sum_const_zero]

private theorem sum_norm_le_card {ι : Type*} (S : Finset ι) (F : ι → ℂ) (B : ℝ)
    (h : ∀ i ∈ S, ‖F i‖ ≤ B) : ‖∑ i ∈ S, F i‖ ≤ S.card*B := by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem bfiCellSum_norm (P U V : Finset ℕ) (F : BoxKernel) {B : ℝ}
    (h : ∀ r ∈ V, ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ P, ∀ n ∈ P, ‖F r i j p n‖ ≤ B) :
    ‖bfiCellSum P U V F‖ ≤ (V.card:ℝ)*U.card^2*P.card^2*B := by
  unfold bfiCellSum
  apply (sum_norm_le_card _ _ _ (fun r hr =>
    sum_norm_le_card _ _ _ (fun i hi =>
      sum_norm_le_card _ _ _ (fun j hj =>
        sum_norm_le_card _ _ _ (fun p hp =>
          sum_norm_le_card _ _ B (h r hr i hi j hj p hp)))))).trans_eq
  ring

end TwinH2.Linnik

#print axioms TwinH2.Linnik.bfiCell_real_projection
#print axioms TwinH2.Linnik.commonWeightedPairSum_eq_bfiCells
#print axioms TwinH2.Linnik.bfiCellSum_norm
