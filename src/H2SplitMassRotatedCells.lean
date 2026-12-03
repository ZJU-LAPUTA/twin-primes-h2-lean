import H2SplitMassRotatedDyadic

/-! Expansion of an individual positive dyadic energy into the actual
Poisson modes. Both short denominator factors have the same dyadic index. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

def rotatedCellKeep (R i j q x y : ℕ) : Prop :=
  q ∈ commonDyadicCell R i ∧ Nat.log2 x=j ∧ Nat.log2 y=j

private theorem prefix_implies_term (a b : ℕ → ℝ)
    (h : ∀ N, (∑ q ∈ Icc 1 N, a q) = ∑ q ∈ Icc 1 N, b q) {q : ℕ} (hq : 0 < q) :
    a q=b q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hI : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  have hN : n+1 ∉ Icc 1 n := by simp
  have hs := h (n+1)
  rw [hI,sum_insert hN,sum_insert hN] at hs
  linarith only [hs,h n]

private def correlationRow (P D : Finset ℕ) (S : ℕ) (g : ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) (q : ℕ) : ℂ :=
  ∑ x ∈ Icc 1 S, ∑ y ∈ Icc 1 S, if q*x ∈ D ∧ q*y ∈ D then
    (q : ℂ)*(g x*star (g y))*((∑ n ∈ P, ∑ l ∈ P, F (q*x) (q*y) n l) : ℂ) else 0

theorem positive_energy_outer_keep (P D U : Finset ℕ) (R S : ℕ) (hU : U ⊆ Icc 1 R)
    (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D U S g M =
      (commonWeightedPairSum P D R S g (fun q _ _ => q ∈ U) (smoothPairCorrelation M)).re := by
  let a (q : ℕ) := (q : ℝ)*∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*
    ‖blockKernel P D (S : ℝ) g q m‖^2
  let b (q : ℕ) := (correlationRow P D S g (smoothPairCorrelation M) q).re
  have hp (N : ℕ) : (∑ q ∈ Icc 1 N, a q) = ∑ q ∈ Icc 1 N, b q := by
    simpa only [a,b,smoothWeightedBlockEnergy,factorRange,Nat.floor_natCast,commonWeightedPairSum,
      and_true,correlationRow,Complex.re_sum] using
      smoothWeightedBlockEnergy_eq_commonPairSum P D N S g M
  have hu : (Icc 1 R).filter (fun q => q ∈ U) = U := by
    ext q
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hU h,h⟩⟩
  calc
    _ = ∑ q ∈ U, b q := sum_congr rfl (fun q hq => prefix_implies_term a b hp (mem_Icc.mp (hU hq)).1)
    _ = ∑ q ∈ Icc 1 R, if q ∈ U then b q else 0 := by rw [← sum_filter,hu]
    _ = _ := by
      unfold commonWeightedPairSum
      rw [Complex.re_sum]
      apply sum_congr rfl
      intro q hq
      by_cases hc : q ∈ U <;> simp [hc,b,correlationRow]

theorem dyadic_cell_energy_eq_correlation (P D : Finset ℕ) (R S i j : ℕ)
    (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M =
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (smoothPairCorrelation M)).re := by
  have hcell : commonDyadicCell R i ⊆ Icc 1 R := filter_subset _ _
  rw [positive_energy_outer_keep P D (commonDyadicCell R i) R S hcell (dyadicInnerWeight j g) M]
  apply congrArg Complex.re
  unfold commonWeightedPairSum
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  by_cases hu : q ∈ commonDyadicCell R i <;> by_cases hx' : Nat.log2 x=j <;>
    by_cases hy' : Nat.log2 y=j <;> simp [rotatedCellKeep,dyadicInnerWeight,hu,hx',hy']

theorem dyadic_cell_energy_three_modes (P D : Finset ℕ) (R S i j : ℕ)
    (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M =
      (weightedCenteredZeroMode P D R S g (rotatedCellKeep R i j) M).re+
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution M)).re+
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (principalPairRemainder M)).re := by
  rw [dyadic_cell_energy_eq_correlation,commonWeightedPairSum_three_terms]
  simp only [Complex.add_re,weightedCenteredZeroMode_eq_commonPairSum]

#print axioms positive_energy_outer_keep
#print axioms dyadic_cell_energy_three_modes
end TwinH2.Linnik
