import H2ValueConvolution
import H2BilinearTail
import BombieriVinogradov.Helpers.Nat.DivisorSumComparison
import BombieriVinogradov.Helpers.Nat.ReciprocalTotientSum
import BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveNonprincipalCard
import BombieriVinogradov.Helpers.RealAnalysis.FiniteAverageBound
import BombieriVinogradov.Helpers.RealAnalysis.PositiveIntervalSplit

/-!
# A finite average bound for actual value convolutions

Large conductors are discharged by the proved bilinear large sieve and Abel
summation. The only remaining input is the explicitly quantified small-
conductor bound for the second masked coefficient. In the three-prime
application it is supplied by prime character Siegel--Walfisz and a finite
bound on the primes removed by the multiplier mask.

No theorem at a level above one half is claimed by this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

def primitiveMaskedNorm (a b : ℕ → ℂ) (M N d k : ℕ) : ℝ :=
  ∑ chi ∈ (primitiveCharacters d).erase 1,
    ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖

theorem primitiveMaskedNorm_nonneg (a b : ℕ → ℂ) (M N d k : ℕ) :
    0 ≤ primitiveMaskedNorm a b M N d k := by
  unfold primitiveMaskedNorm
  positivity

def nonprincipalMean (a b : ℕ → ℂ) (M N Q : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) *
    ∑ chi ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖bilinearCharacterProduct a b M N q chi‖

def conductorRectangle (a b : ℕ → ℂ) (M N Q : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 Q, (1 / (k.totient : ℝ)) *
    ∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k

/-- Hyperbola-to-rectangle enlargement preserves all multiplier masks and
costs the literal reciprocal-totient weight. -/
theorem nonprincipalMean_le_rectangle (a b : ℕ → ℂ) (M N Q : ℕ) :
    nonprincipalMean a b M N Q ≤ conductorRectangle a b M N Q := by
  let h : ℕ → ℕ → ℝ := fun q d =>
    (1 / (q.totient : ℝ)) * primitiveMaskedNorm a b M N d (q / d)
  let g : ℕ → ℕ → ℝ := fun d k =>
    (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) * primitiveMaskedNorm a b M N d k
  have hfirst : nonprincipalMean a b M N Q = ∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, h q d := by
    unfold nonprincipalMean
    apply sum_congr rfl
    intro q hq
    rw [nonprincipal_bilinear_conductor_eq a b M N q (mem_Icc.mp hq).1]
    simp only [h, primitiveMaskedNorm, mul_sum]
  have hsecond :
      (∑ q ∈ Icc 1 Q, ∑ d ∈ q.divisors, h q d) ≤
        ∑ d ∈ Icc 1 Q, ∑ k ∈ Icc 1 Q, g d k := by
    apply BombieriVinogradov.sum_divisors_le_sum_product Q h g
    · intro q d hq hd
      have hqmem : q ∈ Icc 1 Q := hq
      have hqpos : 0 < q := by have := (mem_Icc.mp hqmem).1; omega
      have hdvd : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hqpos
      have hkpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hqpos hdvd) hdpos
      have hw := inv_totient_product_le d (q / d) hdpos hkpos
      rw [Nat.mul_div_cancel' hdvd] at hw
      exact mul_le_mul_of_nonneg_right hw (primitiveMaskedNorm_nonneg a b M N d (q / d))
    · intro d k hd hk
      dsimp only [g]
      exact mul_nonneg (by positivity) (primitiveMaskedNorm_nonneg a b M N d k)
  apply hfirst.le.trans hsecond |>.trans_eq
  unfold conductorRectangle
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  dsimp only [g]
  ring

theorem positive_sum_mask_norm_le (a : ℕ → ℂ) (M q k : ℕ)
    (chi : DirichletCharacter ℂ q) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ n, ‖a n‖ ≤ A) :
    ‖positiveCharacterSum (coprimeMask a k) M q chi‖ ≤ (M : ℝ) * A := by
  rw [positiveCharacterSum_eq_sum_nat]
  calc
    _ ≤ ∑ n ∈ Icc 1 M, ‖coprimeMask a k n * chi (n : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 M, A := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul]
      have hm : ‖coprimeMask a k n‖ ≤ A := by
        unfold coprimeMask
        split_ifs
        · exact ha n
        · simpa using hA
      calc
        _ ≤ ‖coprimeMask a k n‖ * 1 :=
          mul_le_mul_of_nonneg_left (chi.norm_le_one _) (norm_nonneg _)
        _ ≤ A := by simpa using hm
    _ = _ := by simp

theorem small_conductor_block (a b : ℕ → ℂ) (M N d k : ℕ)
    (hd : 0 < d) {A eta : ℝ} (hA : 0 ≤ A) (heta : 0 ≤ eta)
    (ha : ∀ n, ‖a n‖ ≤ A)
    (hb : ∀ chi ∈ (primitiveCharacters d).erase 1,
      ‖positiveCharacterSum (coprimeMask b k) N d chi‖ ≤ eta) :
    (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k ≤ (M : ℝ) * A * eta := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hcard : (((primitiveCharacters d).erase 1).card : ℝ) ≤ d.totient := by
    exact_mod_cast (BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient (N := d))
  have hprod (chi : DirichletCharacter ℂ d) (hchi : chi ∈ (primitiveCharacters d).erase 1) :
      ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖ ≤
        (M : ℝ) * A * eta := by
    unfold bilinearCharacterProduct
    rw [norm_mul]
    exact mul_le_mul (positive_sum_mask_norm_le a M d k chi hA ha) (hb chi hchi)
      (norm_nonneg _) (by positivity)
  have hh := BombieriVinogradov.RealAnalysis.sum_div_le_of_card_le
    ((primitiveCharacters d).erase 1)
    (fun chi => ‖bilinearCharacterProduct (coprimeMask a k) (coprimeMask b k) M N d chi‖)
    hphi hcard (show 0 ≤ (M : ℝ) * A * eta by positivity) hprod
  change (1 / (d.totient : ℝ)) * _ ≤ _
  simpa only [primitiveMaskedNorm, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh

theorem primitive_masked_tail (a b : ℕ → ℂ) (M N k R Q : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    (∑ d ∈ Ioc R Q, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k) ≤
      tailMajorant a b M N R Q := by
  apply le_trans _ (masked_primitive_bilinear_tail a b k M N R Q hR hRQ)
  apply sum_le_sum
  intro d hd
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold primitiveMaskedNorm
  apply sum_le_sum_of_subset_of_nonneg (erase_subset 1 _)
  intro chi hchi hchinot
  positivity

/-- Complete finite mean bound. Its sole analytic input beyond the proved
large sieve is the displayed small-conductor prime-character estimate. -/
theorem nonprincipalMean_bound (a b : ℕ → ℂ) (M N Q R : ℕ)
    (hR : 1 ≤ R) (hRQ : R ≤ Q) {A eta : ℝ} (hA : 0 ≤ A) (heta : 0 ≤ eta)
    (ha : ∀ n, ‖a n‖ ≤ A)
    (hb : ∀ k ∈ Icc 1 Q, ∀ d ∈ Icc 1 R,
      ∀ chi ∈ (primitiveCharacters d).erase 1,
        ‖positiveCharacterSum (coprimeMask b k) N d chi‖ ≤ eta) :
    nonprincipalMean a b M N Q ≤
      (1 + Real.log Q) ^ 2 *
        ((R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q) := by
  have hQ : 1 ≤ Q := hR.trans hRQ
  have hlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have htailnonneg : 0 ≤ tailMajorant a b M N R Q := by
    unfold tailMajorant
    exact mul_nonneg (energyScale_nonneg a b M N) (by positivity)
  have hcommon : 0 ≤ (R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q := by positivity
  have hinner (k : ℕ) (hk : k ∈ Icc 1 Q) :
      (∑ d ∈ Icc 1 Q, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k) ≤
        (R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q := by
    have hs :
        (∑ d ∈ Icc 1 R, (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k) ≤
          (R : ℝ) * ((M : ℝ) * A * eta) := by
      calc
        _ ≤ ∑ d ∈ Icc 1 R, ((M : ℝ) * A * eta) := by
          apply sum_le_sum
          intro d hd
          exact small_conductor_block a b M N d k (mem_Icc.mp hd).1 hA heta ha (hb k hk d hd)
        _ = _ := by simp
    have hsplit := BombieriVinogradov.RealAnalysis.sum_Icc_le_sum_Icc_add_sum_Ioc
      (fun d => (1 / (d.totient : ℝ)) * primitiveMaskedNorm a b M N d k)
      (fun d => mul_nonneg (by positivity) (primitiveMaskedNorm_nonneg a b M N d k)) R Q
    exact hsplit.trans (add_le_add hs (primitive_masked_tail a b M N k R Q hR hRQ))
  apply (nonprincipalMean_le_rectangle a b M N Q).trans
  unfold conductorRectangle
  calc
    _ ≤ ∑ k ∈ Icc 1 Q, (1 / (k.totient : ℝ)) *
        ((R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q) := by
      apply sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hinner k hk) (by positivity)
    _ = (∑ k ∈ Icc 1 Q, 1 / (k.totient : ℝ)) *
        ((R : ℝ) * ((M : ℝ) * A * eta) + tailMajorant a b M N R Q) :=
      (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (BombieriVinogradov.sum_one_div_totient_le_one_add_log_sq Q) hcommon

#print axioms nonprincipalMean_le_rectangle
#print axioms small_conductor_block
#print axioms nonprincipalMean_bound

end TwinH2.CharacterBilinear
