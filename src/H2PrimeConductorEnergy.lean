import H2ConductorMasks
import H2PrimeUnitMaskNorm
import BombieriVinogradov.Helpers.DirichletCharacter.NonprincipalCard
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Removing the imprimitive unit mask at bounded additive cost

All character sums below use one and the same finite prime set.  The lift to
an ambient modulus is exactly its coprimality mask.  The estimate is performed
before conductor reindexing, so the bounded error is paid once per ambient
character and does not acquire an extra divisor multiplicity.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve

namespace TwinH2.Linnik

def finitePrimeCharacterSum (P : Finset ℕ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) : ℂ := ∑ p ∈ P, χ (p : ZMod q)

def nonprincipalCharacterEnergy (P : Finset ℕ) (q : ℕ) [NeZero q] : ℝ :=
  (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
    ‖finitePrimeCharacterSum P q χ‖^2) / (q.totient : ℝ)

def primitiveDivisorCharacterEnergy (P : Finset ℕ) (q : ℕ) : ℝ :=
  (∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
    ‖finitePrimeCharacterSum P d χ‖^2) / (q.totient : ℝ)

theorem changeLevel_nat_full_mask {d q : ℕ} (hdq : d ∣ q)
    (χ : DirichletCharacter ℂ d) (n : ℕ) :
    DirichletCharacter.changeLevel hdq χ (n : ZMod q) =
      if n.Coprime q then χ (n : ZMod d) else 0 := by
  by_cases hnq : n.Coprime q
  · rw [if_pos hnq]
    have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hdq
      (Nat.isCoprime_iff_coprime.mpr hnq)
    simpa only [Int.cast_natCast] using hh
  · rw [if_neg hnq]
    exact (DirichletCharacter.changeLevel hdq χ).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hnq)

theorem finite_character_sum_eq_primitive_mask (P : Finset ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    finitePrimeCharacterSum P q χ =
      ∑ p ∈ P.filter (fun p => p.Coprime q),
        χ.primitiveCharacter (p : ZMod χ.conductor) := by
  unfold finitePrimeCharacterSum
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  simp only [changeLevel_nat_full_mask, sum_filter]

theorem short_prime_primitive_sum_difference {Y a θ : ℝ} {q : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hq : 0 < q) (hqY : (q : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ))
    (χ : DirichletCharacter ℂ q) :
    ‖finitePrimeCharacterSum P q χ -
      finitePrimeCharacterSum P χ.conductor χ.primitiveCharacter‖ ≤ 6 := by
  rw [finite_character_sum_eq_primitive_mask]
  unfold finitePrimeCharacterSum
  rw [norm_sub_rev]
  exact TwinH2.PrimeConditions.short_prime_unit_mask_norm_le_six
    hY ha hθ hq hqY P hP
    (fun p => χ.primitiveCharacter (p : ZMod χ.conductor))
    (fun p hp => χ.primitiveCharacter.norm_le_one _)

theorem norm_sq_le_primitive_plus (z w : ℂ) (h : ‖z-w‖ ≤ 6) :
    ‖z‖^2 ≤ 2*‖w‖^2+72 := by
  have hz : ‖z‖ ≤ ‖w‖+6 := by
    calc
      ‖z‖ = ‖(z-w)+w‖ := by congr 1; ring
      _ ≤ ‖z-w‖+‖w‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hs := mul_self_le_mul_self (norm_nonneg z) hz
  nlinarith [sq_nonneg (‖w‖-6)]

/-- The ambient normalized nonprincipal mean is controlled by the primitive
divisor mean of the common unmasked sequence, with a bounded additive error. -/
theorem short_prime_nonprincipal_energy_le {Y a θ : ℝ} {q : ℕ} [NeZero q]
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hqY : (q : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    nonprincipalCharacterEnergy P q ≤ 2*primitiveDivisorCharacterEnergy P q+72 := by
  let F := fun (d : ℕ) (χ : DirichletCharacter ℂ d) =>
    ‖finitePrimeCharacterSum P d χ‖^2
  have hsum :
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖finitePrimeCharacterSum P q χ‖^2) ≤
      2*(∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
        ‖finitePrimeCharacterSum P d χ‖^2) + 72*(q.totient : ℝ) := by
    calc
      _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (2*F χ.conductor χ.primitiveCharacter+72) := by
        apply sum_le_sum
        intro χ hχ
        exact norm_sq_le_primitive_plus _ _
          (short_prime_primitive_sum_difference hY ha hθ (NeZero.pos q) hqY P hP χ)
      _ = 2*(∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
          ‖finitePrimeCharacterSum P d χ‖^2) +
          72*((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        rw [BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors F]
        dsimp only [F]
        ring
      _ ≤ _ := by
        have hc := BombieriVinogradov.DirichletCharacter.card_nonprincipal_add_one_eq_totient (N := q)
        have hcR : ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ (q.totient : ℝ) := by
          exact_mod_cast (by omega : (univ.erase (1 : DirichletCharacter ℂ q)).card ≤ q.totient)
        linarith
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  unfold nonprincipalCharacterEnergy primitiveDivisorCharacterEnergy
  calc
    _ ≤ (2*(∑ d ∈ q.divisors, ∑ χ ∈ (primitiveCharacters d).erase 1,
        ‖finitePrimeCharacterSum P d χ‖^2) + 72*(q.totient : ℝ))/(q.totient : ℝ) :=
      div_le_div_of_nonneg_right hsum hφ.le
    _ = _ := by field_simp

#print axioms changeLevel_nat_full_mask
#print axioms finite_character_sum_eq_primitive_mask
#print axioms short_prime_primitive_sum_difference
#print axioms short_prime_nonprincipal_energy_le
end TwinH2.Linnik
