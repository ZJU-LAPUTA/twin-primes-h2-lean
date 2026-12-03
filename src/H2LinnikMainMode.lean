import H2LinnikPoisson
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryBetaCovariance

/-!
# The actual centered common-q zero frequency

The three principal-subtraction terms have the same zero mode. Their errors
are bounded uniformly using proved arithmetic Poisson estimates. The remaining
zero mode is a short-variable covariance modulo gcd(d1,d2). Its average over
the modulus factors is not bounded in this module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

def mixedSmoothCount (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => (m*n2).Coprime d2)

def coprimeSmoothCount (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => (m*n1).Coprime d1) (fun m => (m*n2).Coprime d2)

def principalZeroMode (M : ℝ) (d1 d2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass)/((d1.lcm d2:ℝ)*((d1.gcd d2).totient:ℝ))

def centeredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (M*dyadicCutoffMass/(d1.lcm d2:ℝ))*
    ((if Nat.ModEq (d1.gcd d2) n1 n2 then (1:ℝ) else 0)-1/((d1.gcd d2).totient:ℝ))

theorem mixed_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass/d1)*
      ∑ t ∈ d2.divisors.filter (fun t => t.Coprime d1), (ArithmeticFunction.moebius t:ℝ)/t)/
        (d2.totient:ℝ) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      ((∑ t ∈ d2.divisors.filter (fun t => t.Coprime d1),
        (ArithmeticFunction.moebius t:ℝ)/t)/d1)/(d2.totient:ℝ) := by ring
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d1*d2:ℕ)))/(d2.totient:ℝ) := by
      rw [restricted_moebius_density hd1.ne' hd2.ne']
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring

theorem coprime_zero_density {d1 d2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2) (M : ℝ) :
    ((M*dyadicCutoffMass)*((d1*d2).totient:ℝ)/(d1*d2:ℕ))/
      ((d1.totient:ℝ)*(d2.totient:ℝ)) = principalZeroMode M d1 d2 := by
  calc
    _ = (M*dyadicCutoffMass)*
      (((d1*d2).totient:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)*(d1*d2:ℕ))) := by ring
    _ = _ := by rw [totient_pair_density_eq_lcm hd1.ne' hd2.ne']; unfold principalZeroMode; ring

theorem principalZeroMode_comm (M : ℝ) (d1 d2 : ℕ) :
    principalZeroMode M d1 d2 = principalZeroMode M d2 d1 := by
  simp only [principalZeroMode,Nat.lcm_comm,Nat.gcd_comm]

theorem mixedSmoothCount_normalized_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → n1.Coprime d1 → n2.Coprime d2 →
      |mixedSmoothCount M d1 d2 n1 n2/(d2.totient:ℝ)-principalZeroMode M d1 d2| ≤
        C*(d2.divisors.card:ℝ)/(d2.totient:ℝ) := by
  obtain ⟨C,hC,hbound⟩ := scaledDyadicCutoff_finset_coprime_progression_uniform_error
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 ho1 hn1 hn2 => ?_⟩
  have ha : Int.gcd (2:ℤ) d1 = 1 := by change Nat.Coprime 2 d1; exact ho1.symm
  have hb := hbound M hM (dyadicCutoffNatSupport M)
    (scaledDyadicCutoff_mem_natSupport hM) d1 d2 n1 hd1 hd2.ne' hn1 2 ha
  have he : mixedSmoothCount M d1 d2 n1 n2 =
      ∑ m ∈ dyadicCutoffNatSupport M,
        if m.Coprime d2 ∧ Int.ModEq d1 ((m:ℤ)*n1) 2 then scaledDyadicCutoff M m else 0 := by
    unfold mixedSmoothCount weightedPairCount
    apply sum_congr rfl
    intro m hm
    have hc : (m*n2).Coprime d2 ↔ m.Coprime d2 := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left hn2
    simp only [hc,nat_product_modEq_iff,and_comm]
  have hφ : (0:ℝ) < (d2.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd2)
  rw [← mixed_zero_density hd1 hd2 M,← sub_div,abs_div,
    abs_of_pos hφ,he]
  exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)

theorem coprimeSmoothCount_normalized_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → n1.Coprime d1 → n2.Coprime d2 →
      |coprimeSmoothCount M d1 d2 n1 n2/((d1.totient:ℝ)*(d2.totient:ℝ))-
          principalZeroMode M d1 d2| ≤
        C*((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := scaledDyadicCutoff_finset_coprime_uniform_error
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 hn1 hn2 => ?_⟩
  have hb := hbound M hM (dyadicCutoffNatSupport M)
    (scaledDyadicCutoff_mem_natSupport hM) (d1*d2) (mul_ne_zero hd1.ne' hd2.ne')
  have he : coprimeSmoothCount M d1 d2 n1 n2 =
      ∑ m ∈ dyadicCutoffNatSupport M,
        if m.Coprime (d1*d2) then scaledDyadicCutoff M m else 0 := by
    unfold coprimeSmoothCount weightedPairCount
    apply sum_congr rfl
    intro m hm
    have hc1 : (m*n1).Coprime d1 ↔ m.Coprime d1 := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left hn1
    have hc2 : (m*n2).Coprime d2 ↔ m.Coprime d2 := by
      rw [Nat.coprime_mul_iff_left]
      exact and_iff_left hn2
    simp only [hc1,hc2,Nat.coprime_mul_iff_right]
  have hφ : (0:ℝ) < (d1.totient:ℝ)*(d2.totient:ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1))
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd2))
  rw [← coprime_zero_density hd1 hd2 M,← sub_div,abs_div,
    abs_of_pos hφ,he]
  exact div_le_div_of_nonneg_right hb (by positivity)

theorem crtZeroFrequency_sub_principal {d1 d2 n1 n2 : ℕ}
    (hn1 : n1.Coprime d1) (hn2 : n2.Coprime d2) (M : ℝ) :
    crtZeroFrequency M d1 d2 n1 n2-principalZeroMode M d1 d2 =
      centeredZeroMode M d1 d2 n1 n2 := by
  by_cases hc : Nat.ModEq (d1.gcd d2) n1 n2
  · have hp : crtCompatible d1 d2 n1 n2 := ⟨hn1,hn2,hc⟩
    simp only [crtZeroFrequency,if_pos hp,principalZeroMode,centeredZeroMode,if_pos hc]
    ring
  · have hp : ¬ crtCompatible d1 d2 n1 n2 := fun h => hc h.2.2
    simp only [crtZeroFrequency,if_neg hp,principalZeroMode,centeredZeroMode,if_neg hc]
    ring

/-- The true zero mode plus the signed RR nonzero Fourier series, with a proved
uniform error for the three principal-subtraction terms. The covariance itself
still requires an average estimate. -/
theorem centeredCorrelation_zero_mode_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → d2.Coprime 2 →
      n1.Coprime d1 → n2.Coprime d2 →
      |weightedCenteredCorrelation (dyadicCutoffNatSupport M)
          (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 -
        centeredZeroMode M d1 d2 n1 n2 -
          (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re| ≤
      C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
        ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) := by
  obtain ⟨CU,hCU,hU⟩ := coprimeSmoothCount_normalized_uniform
  obtain ⟨CV,hCV,hV⟩ := mixedSmoothCount_normalized_uniform
  refine ⟨CU+CV,by positivity,fun M hM d1 d2 n1 n2 hd1 hd2 ho1 ho2 hn1 hn2 => ?_⟩
  have h1 := hV M hM d1 d2 n1 n2 hd1 hd2 ho1 hn1 hn2
  have h2 := hV M hM d2 d1 n2 n1 hd2 hd1 ho2 hn2 hn1
  rw [← principalZeroMode_comm M d1 d2] at h2
  have h3 := hU M hM d1 d2 n1 n2 hd1 hd2 hn1 hn2
  let x := mixedSmoothCount M d1 d2 n1 n2/(d2.totient:ℝ)-principalZeroMode M d1 d2
  let y := mixedSmoothCount M d2 d1 n2 n1/(d1.totient:ℝ)-principalZeroMode M d1 d2
  let z := coprimeSmoothCount M d1 d2 n1 n2/((d1.totient:ℝ)*(d2.totient:ℝ))-
    principalZeroMode M d1 d2
  have he : weightedCenteredCorrelation (dyadicCutoffNatSupport M)
      (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 -
        centeredZeroMode M d1 d2 n1 n2 -
          (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re = -x-y+z := by
    rw [weightedCenteredCorrelation_eq_poisson hM hd1 hd2 ho1 ho2,
      ← crtZeroFrequency_sub_principal hn1 hn2 M]
    dsimp [x,y,z,poissonCenteredExpression,mixedSmoothCount,coprimeSmoothCount]
    have hcomm : weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
        (fun m => (m*n1).Coprime d1) (fun m => Nat.ModEq d2 (m*n2) 2) =
        weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
        (fun m => Nat.ModEq d2 (m*n2) 2) (fun m => (m*n1).Coprime d1) := by
      simp only [weightedPairCount,and_comm]
    rw [hcomm]
    ring
  rw [he]
  have habs : |-x-y+z| ≤ |x|+|y|+|z| := by
    calc
      _ ≤ |-x-y|+|z| := abs_add_le _ _
      _ ≤ (|x|+|y|)+|z| := add_le_add
        (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (-x) (-y)) le_rfl
  apply habs.trans
  have hnon1 : 0 ≤ (d2.divisors.card:ℝ)/(d2.totient:ℝ) := by positivity
  have hnon2 : 0 ≤ (d1.divisors.card:ℝ)/(d1.totient:ℝ) := by positivity
  have hnon3 : 0 ≤ ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)) := by positivity
  rw [mul_div_assoc] at h1 h2 h3
  change |x| ≤ _ at h1
  change |y| ≤ _ at h2
  change |z| ≤ _ at h3
  calc
    _ ≤ CV*((d2.divisors.card:ℝ)/(d2.totient:ℝ))+
        CV*((d1.divisors.card:ℝ)/(d1.totient:ℝ))+
        CU*(((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) :=
      add_le_add (add_le_add h1 h2) h3
    _ ≤ (CU+CV)*((d2.divisors.card:ℝ)/(d2.totient:ℝ))+
        (CU+CV)*((d1.divisors.card:ℝ)/(d1.totient:ℝ))+
        (CU+CV)*(((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le) hnon1)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCU.le) hnon2))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV.le) hnon3)
    _ = _ := by ring

def unitCenteredZeroMode (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if n1.Coprime d1 ∧ n2.Coprime d2 then centeredZeroMode M d1 d2 n1 n2 else 0

theorem weightedCenteredCorrelation_eq_zero_of_nonunit_left
    (T : Finset ℕ) (w : ℕ → ℝ) {d1 d2 n1 n2 : ℕ}
    (ho1 : d1.Coprime 2) (hn1 : ¬ n1.Coprime d1) :
    weightedCenteredCorrelation T w d1 d2 n1 n2 = 0 := by
  apply sum_eq_zero
  intro m hm
  have hmn : ¬ (m*n1).Coprime d1 := fun h => hn1 (Nat.coprime_mul_iff_left.mp h).2
  rw [classDefect_eq_zero_of_not_coprime ho1 hmn,mul_zero,zero_mul]

theorem weightedCenteredCorrelation_eq_zero_of_nonunit_right
    (T : Finset ℕ) (w : ℕ → ℝ) {d1 d2 n1 n2 : ℕ}
    (ho2 : d2.Coprime 2) (hn2 : ¬ n2.Coprime d2) :
    weightedCenteredCorrelation T w d1 d2 n1 n2 = 0 := by
  apply sum_eq_zero
  intro m hm
  have hmn : ¬ (m*n2).Coprime d2 := fun h => hn2 (Nat.coprime_mul_iff_left.mp h).2
  rw [classDefect_eq_zero_of_not_coprime ho2 hmn,mul_zero]

/-- The zero mode retains both multiplier-unit masks, including when the
short primes divide one of the large modulus factors. -/
theorem guarded_centered_zero_mode_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → d2.Coprime 2 →
      |weightedCenteredCorrelation (dyadicCutoffNatSupport M)
          (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 -
        unitCenteredZeroMode M d1 d2 n1 n2 -
          (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re| ≤
      C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
        ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) := by
  obtain ⟨C,hC,hbound⟩ := centeredCorrelation_zero_mode_uniform
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 ho1 ho2 => ?_⟩
  by_cases hu : n1.Coprime d1 ∧ n2.Coprime d2
  · simpa only [unitCenteredZeroMode,if_pos hu] using
      hbound M hM d1 d2 n1 n2 hd1 hd2 ho1 ho2 hu.1 hu.2
  · have hz : weightedCenteredCorrelation (dyadicCutoffNatSupport M)
        (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2 = 0 := by
      rcases not_and_or.mp hu with hn1 | hn2
      · exact weightedCenteredCorrelation_eq_zero_of_nonunit_left _ _ ho1 hn1
      · exact weightedCenteredCorrelation_eq_zero_of_nonunit_right _ _ ho2 hn2
    have hc : ¬ crtCompatible d1 d2 n1 n2 := fun h => hu ⟨h.1,h.2.1⟩
    simp only [hz,unitCenteredZeroMode,if_neg hu,crtNonzeroFrequency,if_neg hc,
      tsum_zero,Complex.zero_re,sub_zero,abs_zero]
    positivity

#print axioms mixedSmoothCount_normalized_uniform
#print axioms coprimeSmoothCount_normalized_uniform
#print axioms centeredCorrelation_zero_mode_uniform
#print axioms guarded_centered_zero_mode_uniform
end TwinH2.Linnik
