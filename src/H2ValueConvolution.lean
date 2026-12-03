import H2ConductorMasks
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import BombieriVinogradov.Assembly.VaughanMeanValue.FourierBridge
import BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues
import BombieriVinogradov.Helpers.DirichletCharacter.FinitePrincipalSeparation

/-!
# Literal arithmetic-progression defect of a value convolution

The main term below is the product-weighted coprime count divided by phi(q).
It is not replaced by a density approximation. This is the finite bridge
from a convolution in the values m*n to the masked conductor estimates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

def residueCount (a b : ℕ → ℂ) (M N q : ℕ) (r : ZMod q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if r = ((m * n : ℕ) : ZMod q) then a m * b n else 0

def coprimeCount (a b : ℕ → ℂ) (M N q : ℕ) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if (m * n).Coprime q then a m * b n else 0

def valueConvolutionDefect (a b : ℕ → ℂ) (M N q : ℕ) (r : ZMod q) : ℂ :=
  residueCount a b M N q r - coprimeCount a b M N q / (q.totient : ℂ)

theorem bilinear_eq_double (a b : ℕ → ℂ) (M N q : ℕ)
    (chi : DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N q chi =
      ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        a m * b n * chi ((m * n : ℕ) : ZMod q) := by
  rw [bilinearCharacterProduct, positiveCharacterSum_eq_sum_nat,
    positiveCharacterSum_eq_sum_nat, sum_mul_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  simp only [Nat.cast_mul, map_mul]
  ring

theorem bilinear_principal_eq (a b : ℕ → ℂ) (M N q : ℕ) :
    bilinearCharacterProduct a b M N q 1 = coprimeCount a b M N q := by
  rw [bilinear_eq_double]
  unfold coprimeCount
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  rw [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp

theorem bilinear_orthogonality (a b : ℕ → ℂ) (M N q : ℕ) [NeZero q]
    (r : (ZMod q)ˣ) :
    (∑ chi : DirichletCharacter ℂ q,
      chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi) =
      (q.totient : ℂ) * residueCount a b M N q r := by
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
        (a m * b n) * ∑ chi : DirichletCharacter ℂ q,
          chi ((r : ZMod q)⁻¹) * chi ((m * n : ℕ) : ZMod q) := by
      simp_rw [bilinear_eq_double, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro m hm
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro chi hchi
      ring
    _ = _ := by
      simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) r.isUnit]
      unfold residueCount
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      split_ifs <;> ring

theorem value_defect_eq_nonprincipal (a b : ℕ → ℂ) (M N q : ℕ)
    [NeZero q] (r : (ZMod q)ˣ) :
    valueConvolutionDefect a b M N q r =
      (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi) /
        (q.totient : ℂ) := by
  have hOne : (1 : DirichletCharacter ℂ q) ((r : ZMod q)⁻¹) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply_coe r⁻¹
  have hs := sum_erase_add
    (univ : Finset (DirichletCharacter ℂ q))
    (fun chi => chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi)
    (mem_univ (1 : DirichletCharacter ℂ q))
  rw [hOne, one_mul, bilinear_principal_eq, bilinear_orthogonality] at hs
  have hphi : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (eq_div_iff hphi).mpr
  unfold valueConvolutionDefect
  rw [sub_mul, div_mul_cancel₀ _ hphi, mul_comm]
  exact sub_eq_iff_eq_add.mpr hs.symm

/-- The main term is removed exactly before the triangle inequality. -/
theorem norm_value_defect_le_nonprincipal (a b : ℕ → ℂ) (M N q : ℕ)
    [NeZero q] (r : (ZMod q)ˣ) :
    ‖valueConvolutionDefect a b M N q r‖ ≤
      (1 / (q.totient : ℝ)) *
        ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖bilinearCharacterProduct a b M N q chi‖ := by
  rw [value_defect_eq_nonprincipal, norm_div, Complex.norm_natCast]
  have hn :
      ‖∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        chi ((r : ZMod q)⁻¹) * bilinearCharacterProduct a b M N q chi‖ ≤
        ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖bilinearCharacterProduct a b M N q chi‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro chi hchi
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (chi.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  calc
    _ ≤ (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖bilinearCharacterProduct a b M N q chi‖) / (q.totient : ℝ) :=
      div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Actual value-convolution AP error bounded by literal masked primitive
products, uniformly in every reduced residue. No coprimality of the modulus
factors is required. -/
theorem norm_value_defect_le_masked_conductors (a b : ℕ → ℂ) (M N q : ℕ)
    [NeZero q] (r : (ZMod q)ˣ) :
    ‖valueConvolutionDefect a b M N q r‖ ≤
      (1 / (q.totient : ℝ)) *
        ∑ d ∈ q.divisors, ∑ chi ∈ (primitiveCharacters d).erase 1,
          ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
            M N d chi‖ := by
  rw [← nonprincipal_bilinear_conductor_eq a b M N q (NeZero.pos q)]
  exact norm_value_defect_le_nonprincipal a b M N q r

#print axioms bilinear_orthogonality
#print axioms value_defect_eq_nonprincipal
#print axioms norm_value_defect_le_masked_conductors

end TwinH2.CharacterBilinear
