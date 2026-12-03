import H2BFIOuterWeights

/-! Extend the actual odd small-column subset by zero inside the joint BFI coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8

namespace TwinH2.Linnik

theorem bfi_extend_odd_columns (f : ℕ → ℂ) (t : ℕ) (Q ξ : ℝ)
    (U : Finset ℕ) (sign A : ℤ) (H J : ℕ) (hU : U ⊆ Icc 1 J) (x : ShiftRow) :
    (∑ j ∈ U, ∑ h ∈ Icc 1 H, separatedAlpha f t (Q/(2*(t : ℝ))) ξ (sign*(h : ℤ)) j *
      (if bfiOuterParity t x then
        if j.Coprime 2 then atom A (x.p*x.s) x.d x.k (h,j) else 0 else 0)) =
    if bfiOuterParity t x then
      bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k else 0 := by
  by_cases hp : bfiOuterParity t x
  · simp only [if_pos hp,bfiRowValue,sum_product]
    rw [Finset.sum_comm (s := Icc 1 H) (t := Icc 1 J)]
    calc
      _ = ∑ j ∈ U, ∑ h ∈ Icc 1 H,
            bfiColumnAlpha f t Q U sign ξ h j * atom A (x.p*x.s) x.d x.k (h,j) := by
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro h _
        by_cases hodd : j.Coprime 2
        · simp only [bfiColumnAlpha,if_pos (show j ∈ U ∧ j.Coprime 2 from ⟨hj,hodd⟩),if_pos hodd]
        · simp only [bfiColumnAlpha,if_neg (fun z : j ∈ U ∧ j.Coprime 2 => hodd z.2),
            if_neg hodd,zero_mul,mul_zero]
      _ = _ := sum_subset hU (fun j _ hj => sum_eq_zero (fun h _ => by
        simp only [bfiColumnAlpha,if_neg (fun z : j ∈ U ∧ j.Coprime 2 => hj z.1),zero_mul]))
  · simp only [if_neg hp,mul_zero,sum_const_zero]

#print axioms bfi_extend_odd_columns

end TwinH2.Linnik

