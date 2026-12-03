import H2SplitBFIBoxSum
import H2SplitMassRotatedParity
import H2SplitMassRotatedCells
import H2SplitFouvryGruppBlocks

/-! Exact odd dyadic carriers of a real physical cell, with the true
complex weights and the original principal-subtraction modulus domain. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik

def bfiOddCell (B i : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun r => r.Coprime 2 ∧ Nat.log2 r=i)

theorem bfiOddCell_spec {B i r : ℕ} (hr : r ∈ bfiOddCell B i) :
    0<r ∧ r≤B ∧ 2^i ≤ r ∧ r<2*2^i ∧ r.Coprime 2 := by
  obtain ⟨h,hcop,hlog⟩ := mem_filter.mp hr
  have hx : r ∈ commonDyadicCell B i := mem_filter.mpr ⟨h,hlog⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp (fg_dyadic_support B i hx)
  exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,hl,hu,hcop⟩

private theorem filter_bfiCells (P U V : Finset ℕ) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] (F : BoxKernel) :
    bfiCellSum P (U.filter p) (V.filter q) F =
      bfiCellSum P U V (fun r i j n k => if q r ∧ p i ∧ p j then F r i j n k else 0) := by
  unfold bfiCellSum
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases hr : q r
  · rw [if_pos hr,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : p i
    · rw [if_pos hi,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : p j
      · simp only [if_pos hj,if_pos (show q r ∧ p i ∧ p j from ⟨hr,hi,hj⟩)]
      · simp only [if_neg hj,if_neg (show ¬(q r ∧ p i ∧ p j) from fun h => hj h.2.2),
          sum_const_zero]
    · rw [if_neg hi]
      symm
      apply sum_eq_zero
      intro j _
      simp only [if_neg (show ¬(q r ∧ p i ∧ p j) from fun h => hi h.2.1),sum_const_zero]
  · simp only [if_neg hr]
    symm
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [if_neg (show ¬(q r ∧ p i ∧ p j) from fun h => hr h.1),sum_const_zero]

theorem rotated_cell_eq_odd_box {Y u : ℝ} (hY : 0<Y) (P : Finset ℕ) (g : ℕ → ℂ)
    (i j : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    commonWeightedPairSum P (boxModuli (Y^(541/1000 : ℝ))) R S g (rotatedCellKeep R i j) F =
      bfiCellSum P (bfiOddCell S j) (bfiOddCell R i) (fun r x y n k =>
        (r:ℂ)*(g x*star (g y))*(F (r*x) (r*y) n k:ℂ)) := by
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  dsimp only
  rw [rotated_full_pairSum_parity hY P g (rotatedCellKeep R i j) F]
  unfold bfiOddCell
  refine Eq.trans ?_ (filter_bfiCells P (Icc 1 S) (Icc 1 R)
    (fun x => x.Coprime 2 ∧ Nat.log2 x=j) (fun r => r.Coprime 2 ∧ Nat.log2 r=i)
    (fun r x y n k => (r:ℂ)*(g x*star (g y))*(F (r*x) (r*y) n k:ℂ))).symm
  unfold bfiCellSum
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hm : r ∈ commonDyadicCell R i ↔ Nat.log2 r=i := by
    simp only [commonDyadicCell,mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hr,h⟩⟩
  have he : (r.Coprime 2 ∧ x.Coprime 2 ∧ y.Coprime 2 ∧ rotatedCellKeep R i j r x y) ↔
      ((r.Coprime 2 ∧ Nat.log2 r=i) ∧ (x.Coprime 2 ∧ Nat.log2 x=j) ∧
        (y.Coprime 2 ∧ Nat.log2 y=j)) := by
    unfold rotatedCellKeep
    rw [hm]
    tauto
  by_cases hl : r.Coprime 2 ∧ x.Coprime 2 ∧ y.Coprime 2 ∧ rotatedCellKeep R i j r x y
  · simp only [if_pos hl,if_pos (he.mp hl),Complex.ofReal_sum,mul_sum]
  · simp only [if_neg hl,if_neg (fun h => hl (he.mpr h)),sum_const_zero]

end TwinH2.Linnik

#print axioms TwinH2.Linnik.bfiOddCell_spec
#print axioms TwinH2.Linnik.rotated_cell_eq_odd_box
