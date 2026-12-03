import H2CharacterBilinear
import BombieriVinogradov.Helpers.DirichletCharacter.ConductorSumReindex

/-!
# Exact conductor lifting for a value convolution

Every imprimitive character is replaced by its primitive character and the
literal coprime-to-multiplier mask. There is no averaging assumption here.
The conductor reindexing input is from the pinned Bombieri--Vinogradov library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

theorem changeLevel_nat_mask (q k n : ℕ) (chi : DirichletCharacter ℂ q) :
    DirichletCharacter.changeLevel (dvd_mul_right q k) chi (n : ZMod (q * k)) =
      if n.Coprime k then chi (n : ZMod q) else 0 := by
  by_cases hnk : n.Coprime k
  · rw [if_pos hnk]
    by_cases hnq : n.Coprime q
    · have hh := DirichletCharacter.changeLevel_eq_cast_of_dvd' chi
        (dvd_mul_right q k) (Nat.isCoprime_iff_coprime.mpr (hnq.mul_right hnk))
      simpa only [Int.cast_natCast] using hh
    · have hqzero : chi (n : ZMod q) = 0 :=
        chi.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hnq)
      have hfull : ¬ n.Coprime (q * k) := fun h => hnq (h.of_dvd_right (dvd_mul_right q k))
      rw [hqzero]
      exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
        (by simpa only [ZMod.isUnit_iff_coprime] using hfull)
  · rw [if_neg hnk]
    have hfull : ¬ n.Coprime (q * k) := fun h => hnk (h.of_dvd_right (dvd_mul_left k q))
    exact (DirichletCharacter.changeLevel (dvd_mul_right q k) chi).map_nonunit
      (by simpa only [ZMod.isUnit_iff_coprime] using hfull)

theorem positive_sum_changeLevel_mask (a : ℕ → ℂ) (M q k : ℕ)
    (chi : DirichletCharacter ℂ q) :
    positiveCharacterSum a M (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      positiveCharacterSum (coprimeMask a k) M q chi := by
  unfold positiveCharacterSum intervalCharacterSum positiveIntervalCoefficients
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 ≤ n := le_of_lt (mem_Ioc.mp hn).1
  have hcast (d : ℕ) : (n.toNat : ZMod d) = (n : ZMod d) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  rw [← hcast (q * k), ← hcast q, changeLevel_nat_mask]
  unfold coprimeMask
  split_ifs <;> simp

theorem bilinear_changeLevel_mask (a b : ℕ → ℂ) (M N q k : ℕ)
    (chi : DirichletCharacter ℂ q) :
    bilinearCharacterProduct a b M N (q * k)
        (DirichletCharacter.changeLevel (dvd_mul_right q k) chi) =
      bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N q chi := by
  unfold bilinearCharacterProduct
  rw [positive_sum_changeLevel_mask, positive_sum_changeLevel_mask]

theorem bilinear_changeLevel_mask_of_dvd (a b : ℕ → ℂ) (M N : ℕ)
    {d q : ℕ} (hd : d ∣ q) (hq : 0 < q) (chi : DirichletCharacter ℂ d) :
    bilinearCharacterProduct a b M N q (DirichletCharacter.changeLevel hd chi) =
      bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
        M N d chi := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨k, rfl⟩ := hd
  simpa only [Nat.mul_div_cancel_left _ hdpos] using
    bilinear_changeLevel_mask a b M N d k chi

/-- Exact reindexing of all nonprincipal character products, not an upper
bound formed after discarding the multiplier mask. -/
theorem nonprincipal_bilinear_conductor_eq (a b : ℕ → ℂ) (M N q : ℕ)
    (hq : 0 < q) :
    (∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bilinearCharacterProduct a b M N q chi‖) =
      ∑ d ∈ q.divisors, ∑ chi ∈ (primitiveCharacters d).erase 1,
        ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
          M N d chi‖ := by
  letI : NeZero q := ⟨hq.ne'⟩
  let F := fun (d : ℕ) (chi : DirichletCharacter ℂ d) =>
    ‖bilinearCharacterProduct (coprimeMask a (q / d)) (coprimeMask b (q / d))
      M N d chi‖
  calc
    _ = ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        F chi.conductor chi.primitiveCharacter := by
      apply sum_congr rfl
      intro chi hchi
      dsimp only [F]
      rw [← bilinear_changeLevel_mask_of_dvd a b M N chi.conductor_dvd_level hq,
        chi.changeLevel_primitiveCharacter]
    _ = _ := BombieriVinogradov.DirichletCharacter.sum_nonprincipal_eq_sum_primitive_conductors F

/-- The positive lifting weight splits in the useful direction. -/
theorem inv_totient_product_le (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    1 / ((d * k).totient : ℝ) ≤ (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) := by
  have hdphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hkphi : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hphi : (d.totient : ℝ) * k.totient ≤ (d * k).totient := by
    exact_mod_cast Nat.totient_super_multiplicative d k
  calc
    1 / ((d * k).totient : ℝ) ≤ 1 / ((d.totient : ℝ) * k.totient) :=
      one_div_le_one_div_of_le (mul_pos hdphi hkphi) hphi
    _ = _ := by ring

#print axioms changeLevel_nat_mask
#print axioms positive_sum_changeLevel_mask
#print axioms bilinear_changeLevel_mask_of_dvd
#print axioms nonprincipal_bilinear_conductor_eq
#print axioms inv_totient_product_le

end TwinH2.CharacterBilinear
