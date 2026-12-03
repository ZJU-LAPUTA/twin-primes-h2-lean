import H2LinnikModeSums
import H2LinnikZeroWeights

/-!
# Exact three-term decomposition of the actual smooth dispersion energy

The nonzero-frequency term is kept as the real part of one signed complex
sum.  It is not bounded by the sum of the absolute values of its tuples.
Only the separately controlled zero mode and principal remainder are put
inside norms in the final upper bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
open TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

/-- Expand both product carriers, then collect their modulus factors first. -/
theorem sum_two_products_by_factors (P S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ t1 ∈ P.product S, ∑ t2 ∈ P.product S, f t1.1 t1.2 t2.1 t2.2) =
      ∑ r1 ∈ S, ∑ r2 ∈ S, ∑ n1 ∈ P, ∑ n2 ∈ P, f n1 r1 n2 r2 := by
  calc
    _ = ∑ n1 ∈ P, ∑ r1 ∈ S, ∑ t2 ∈ P.product S, f n1 r1 t2.1 t2.2 :=
      sum_product' P S (fun n1 r1 => ∑ t2 ∈ P.product S, f n1 r1 t2.1 t2.2)
    _ = ∑ n1 ∈ P, ∑ r1 ∈ S, ∑ n2 ∈ P, ∑ r2 ∈ S, f n1 r1 n2 r2 :=
      sum_congr rfl fun n1 _ => sum_congr rfl fun r1 _ => sum_product' P S (f n1 r1)
    _ = ∑ r1 ∈ S, ∑ n1 ∈ P, ∑ n2 ∈ P, ∑ r2 ∈ S, f n1 r1 n2 r2 := sum_comm
    _ = ∑ r1 ∈ S, ∑ n1 ∈ P, ∑ r2 ∈ S, ∑ n2 ∈ P, f n1 r1 n2 r2 :=
      sum_congr rfl fun r1 _ => sum_congr rfl fun n1 _ => sum_comm
    _ = _ := sum_congr rfl fun r1 _ => sum_comm

theorem commonWeightedPairSum_eq_product_sum (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g (fun _ _ _ => True) F =
      ∑ q ∈ Icc 1 R, ∑ t1 ∈ P.product (Icc 1 S), ∑ t2 ∈ P.product (Icc 1 S),
        if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
          (q:ℂ)*(g t1.2*conj (g t2.2))*(F (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
        else 0 := by
  simp only [commonWeightedPairSum, and_true]
  apply sum_congr rfl
  intro q hq
  rw [sum_two_products_by_factors P (Icc 1 S) (fun n1 r1 n2 r2 =>
    if q*r1 ∈ D ∧ q*r2 ∈ D then
      (q:ℂ)*(g r1*conj (g r2))*(F (q*r1) (q*r2) n1 n2:ℂ) else 0)]
  apply sum_congr rfl
  intro r1 hr1
  apply sum_congr rfl
  intro r2 hr2
  by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D
  · simp only [if_pos hc,Complex.ofReal_sum,mul_sum] <;> rfl
  · simp only [if_neg hc,sum_const_zero]

theorem smoothWeightedBlockEnergy_eq_commonPairSum (P D : Finset ℕ)
    (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R:ℝ) (S:ℝ) g M =
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (smoothPairCorrelation M)).re := by
  rw [smoothWeightedBlockEnergy_eq_correlations,commonWeightedPairSum_eq_product_sum]
  simp only [factorRange,Nat.floor_natCast,smoothPairCorrelation]

theorem commonWeightedPairSum_three_terms (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) :
    commonWeightedPairSum P D R S g keep (smoothPairCorrelation M) =
      commonWeightedPairSum P D R S g keep (unitCenteredZeroMode M) +
      commonWeightedPairSum P D R S g keep (nonzeroPairContribution M) +
      commonWeightedPairSum P D R S g keep (principalPairRemainder M) := by
  have he : smoothPairCorrelation M = fun d1 d2 n1 n2 =>
      unitCenteredZeroMode M d1 d2 n1 n2 + nonzeroPairContribution M d1 d2 n1 n2 +
        principalPairRemainder M d1 d2 n1 n2 := by
    funext d1 d2 n1 n2
    unfold principalPairRemainder
    ring
  rw [he,commonWeightedPairSum_add,commonWeightedPairSum_add]

theorem weightedCenteredZeroMode_eq_commonPairSum (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) :
    weightedCenteredZeroMode P D R S g keep M =
      commonWeightedPairSum P D R S g keep (unitCenteredZeroMode M) := rfl

theorem smoothWeightedBlockEnergy_three_terms (P D : Finset ℕ)
    (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R:ℝ) (S:ℝ) g M =
      (weightedCenteredZeroMode P D R S g (fun _ _ _ => True) M).re +
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M)).re +
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder M)).re := by
  rw [smoothWeightedBlockEnergy_eq_commonPairSum,commonWeightedPairSum_three_terms,
    ← weightedCenteredZeroMode_eq_commonPairSum]
  simp only [Complex.add_re]

/-- The only unevaluated term is still one signed real part of the actual
nonzero-frequency sum. -/
theorem smoothWeightedBlockEnergy_le_two_norms_signed_nonzero (P D : Finset ℕ)
    (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R:ℝ) (S:ℝ) g M ≤
      ‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) M‖ +
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M)).re +
      ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder M)‖ := by
  rw [smoothWeightedBlockEnergy_three_terms]
  exact add_le_add (add_le_add (Complex.re_le_norm _) le_rfl)
    (Complex.re_le_norm _)

#print axioms commonWeightedPairSum_eq_product_sum
#print axioms commonWeightedPairSum_three_terms
#print axioms smoothWeightedBlockEnergy_three_terms
#print axioms smoothWeightedBlockEnergy_le_two_norms_signed_nonzero
end TwinH2.Linnik
