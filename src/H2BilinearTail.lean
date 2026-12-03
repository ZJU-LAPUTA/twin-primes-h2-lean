import H2CharacterBilinear
import BombieriVinogradov.Helpers.RealAnalysis.QuadraticCumulativeTail

/-!
# Large-conductor tails for masked value convolutions

This uses the actual bilinear large sieve and the exact finite Abel bound.
The term proportional to Q is retained. It is the classical square-root
level term, and is not asserted to be small above that level.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

def energyScale (a b : ℕ → ℂ) (M N : ℕ) : ℝ :=
  36 * Real.sqrt (positiveCoefficientMass a M) *
    Real.sqrt (positiveCoefficientMass b N)

theorem energyScale_nonneg (a b : ℕ → ℂ) (M N : ℕ) :
    0 ≤ energyScale a b M N := by
  unfold energyScale
  positivity

private theorem sqrt_factor_le {x t E : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t) (hE : 0 ≤ E) :
    Real.sqrt (36 * (x + t ^ 2) * E) ≤
      6 * (Real.sqrt x + t) * Real.sqrt E := by
  have hs : Real.sqrt (x + t ^ 2) ≤ Real.sqrt x + t := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx, mul_nonneg (Real.sqrt_nonneg x) ht]
  calc
    _ = 6 * Real.sqrt (x + t ^ 2) * Real.sqrt E := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 36 * (x + t ^ 2)),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36)]
      norm_num
    _ ≤ _ := by gcongr

theorem masked_primitive_bilinear_expanded (a b : ℕ → ℂ) (k M N Q : ℕ)
    (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      energyScale a b M N *
        (Real.sqrt M * Real.sqrt N + (Real.sqrt M + Real.sqrt N) * Q + (Q : ℝ) ^ 2) := by
  have hEa : 0 ≤ positiveCoefficientMass a M := by
    unfold positiveCoefficientMass
    positivity
  have hEb : 0 ≤ positiveCoefficientMass b N := by
    unfold positiveCoefficientMass
    positivity
  apply (masked_primitive_bilinear a b k M N Q hQ).trans
  calc
    _ ≤ (6 * (Real.sqrt M + Q) * Real.sqrt (positiveCoefficientMass a M)) *
        (6 * (Real.sqrt N + Q) * Real.sqrt (positiveCoefficientMass b N)) :=
      mul_le_mul
        (sqrt_factor_le (Nat.cast_nonneg M) (Nat.cast_nonneg Q) hEa)
        (sqrt_factor_le (Nat.cast_nonneg N) (Nat.cast_nonneg Q) hEb)
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by unfold energyScale; ring

def tailMajorant (a b : ℕ → ℂ) (M N R Q : ℕ) : ℝ :=
  energyScale a b M N *
    (2 * (Real.sqrt M * Real.sqrt N) / (R : ℝ) +
      (Real.sqrt M + Real.sqrt N) * (2 + Real.log Q) + 2 * Q)

/-- The 1/phi(d) tail keeps its exact classical dependence on the conductor cap. -/
theorem masked_primitive_bilinear_tail (a b : ℕ → ℂ) (k M N R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    (∑ q ∈ Ioc R Q, (1 / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤ tailMajorant a b M N R Q := by
  let F : ℕ → ℝ := fun q => ((q : ℝ) / q.totient) *
    ∑ chi ∈ primitiveCharacters q,
      ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi‖
  have hF : ∀ n, 0 ≤ F n := by intro n; dsimp [F]; positivity
  have hb : ∀ j : ℕ, 1 ≤ j → j ≤ Q →
      ∑ q ∈ Icc 1 j, F q ≤ energyScale a b M N *
        (Real.sqrt M * Real.sqrt N + (Real.sqrt M + Real.sqrt N) * j + (j : ℝ) ^ 2) := by
    intro j hj hjQ
    exact masked_primitive_bilinear_expanded a b k M N j hj
  have htail := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    F (energyScale a b M N) (Real.sqrt M * Real.sqrt N) (Real.sqrt M + Real.sqrt N) 1
    (energyScale_nonneg a b M N) (by positivity) (by positivity) (by norm_num) hF hR hRQ
    (by intro j hj hjQ; simpa only [one_mul] using hb j hj hjQ)
  have heq :
      (∑ q ∈ Ioc R Q, (1 / (q.totient : ℝ)) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi‖) =
        ∑ q ∈ Ioc R Q, F q / (q : ℝ) := by
    apply sum_congr rfl
    intro q hq
    have hqpos : 0 < q := lt_of_le_of_lt (Nat.zero_le R) (mem_Ioc.mp hq).1
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have hphine : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hqpos).ne'
    dsimp [F]
    field_simp [hqne, hphine]
  rw [heq]
  simpa only [tailMajorant, one_mul, mul_one] using htail

#print axioms masked_primitive_bilinear_expanded
#print axioms masked_primitive_bilinear_tail

end TwinH2.CharacterBilinear
