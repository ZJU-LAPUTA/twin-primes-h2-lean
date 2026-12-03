import BombieriVinogradov.Assembly.VaughanMeanValue.Bilinear
import Mathlib.Tactic

/-!
# Primitive bilinear blocks for an actual value convolution

The analytic input is the proved primitive-character large sieve in
kimihiro64/bombieri-vinogradov, commit 7a1748306e026825ed6a5555516cc2f28989b2ac.
All coefficients below are literal complex sequences. In particular the
coprime-to-k mask is retained in each sequence before applying the large
sieve, so it does not introduce a character-dependent coefficient.

These are finite estimates for a conductor block. They do not by themselves
assert Bombieri--Vinogradov for the three-prime value convolution.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Finset Real
open scoped BigOperators
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

/-- A modulus-multiplier mask, independent of the primitive conductor. -/
def coprimeMask (a : ℕ → ℂ) (k : ℕ) (n : ℕ) : ℂ :=
  if n.Coprime k then a n else 0

theorem coprimeMask_mass_le (a : ℕ → ℂ) (k M : ℕ) :
    positiveCoefficientMass (coprimeMask a k) M ≤ positiveCoefficientMass a M := by
  unfold positiveCoefficientMass positiveIntervalCoefficients
  apply sum_le_sum
  intro n hn
  unfold coprimeMask
  split_ifs
  · exact le_rfl
  · simp

/-- The same factor 36 as the imported theorem, uniformly in every mask k. -/
theorem masked_primitive_bilinear (a b : ℕ → ℂ) (k M N Q : ℕ)
    (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      Real.sqrt (36 * ((M : ℝ) + (Q : ℝ) ^ 2) * positiveCoefficientMass a M) *
      Real.sqrt (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * positiveCoefficientMass b N) := by
  apply (nonmaximalBilinearLargeSieve M N Q (coprimeMask a k)
    (coprimeMask b k) hQ).trans
  gcongr
  · exact coprimeMask_mass_le a k M
  · exact coprimeMask_mass_le b k N

/-- The unweighted 1/phi(q) conductor block gains 1/D. The original
coefficients remain inside each bilinear product; the bound is uniform in k. -/
theorem masked_primitive_bilinear_block (a b : ℕ → ℂ) (k M N D Q : ℕ)
    (hD : 1 ≤ D) (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc D Q, (1 / (q.totient : ℝ)) *
      ∑ chi ∈ primitiveCharacters q,
        ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
          M N q chi‖) ≤
      (1 / (D : ℝ)) *
      (Real.sqrt (36 * ((M : ℝ) + (Q : ℝ) ^ 2) * positiveCoefficientMass a M) *
      Real.sqrt (36 * ((N : ℝ) + (Q : ℝ) ^ 2) * positiveCoefficientMass b N)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hmajor (q : ℕ) (hq : q ∈ Icc D Q) :
      1 / (q.totient : ℝ) ≤ (1 / (D : ℝ)) * ((q : ℝ) / q.totient) := by
    have hDq : (D : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
    have hratio : (1 : ℝ) ≤ q / (D : ℝ) := (le_div_iff₀ hDpos).mpr (by simpa using hDq)
    calc
      1 / (q.totient : ℝ) ≤ ((q : ℝ) / D) / (q.totient : ℝ) :=
        div_le_div_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ = (1 / (D : ℝ)) * ((q : ℝ) / q.totient) := by ring
  calc
    _ ≤ ∑ q ∈ Icc D Q, (1 / (D : ℝ)) * (((q : ℝ) / q.totient) *
        ∑ chi ∈ primitiveCharacters q,
          ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
            M N q chi‖) := by
      apply sum_le_sum
      intro q hq
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (hmajor q hq) (by positivity)
    _ = (1 / (D : ℝ)) *
        ∑ q ∈ Icc D Q, ((q : ℝ) / q.totient) *
          ∑ chi ∈ primitiveCharacters q,
            ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
              M N q chi‖ := (mul_sum _ _ _).symm
    _ ≤ (1 / (D : ℝ)) *
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / q.totient) *
          ∑ chi ∈ primitiveCharacters q,
            ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k)
              M N q chi‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc hD le_rfl)
      intro q hq hqnot
      positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (masked_primitive_bilinear a b k M N Q hQ)
      (by positivity)

/-- Squared mass of a pointwise-bounded sequence on a positive interval. -/
theorem positive_mass_le (a : ℕ → ℂ) (M : ℕ) (A : ℝ)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A) :
    positiveCoefficientMass a M ≤ (M : ℝ) * A ^ 2 := by
  unfold positiveCoefficientMass positiveIntervalCoefficients
  calc
    _ ≤ ∑ n ∈ Ioc (0 : ℤ) M, A ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact pow_le_pow_left₀ (norm_nonneg _) (ha n.toNat) 2
    _ = (M : ℝ) * A ^ 2 := by simp

#print axioms coprimeMask_mass_le
#print axioms masked_primitive_bilinear
#print axioms masked_primitive_bilinear_block
#print axioms positive_mass_le

end TwinH2.CharacterBilinear
