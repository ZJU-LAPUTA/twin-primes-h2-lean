import H2LinnikModeSums

/-! Rapid decay for the actual common-q nonzero frequencies when the CRT
period is shorter than the smooth scale. The character weights may vary with
the modulus factors, and the permitted pairs may obey an arbitrary mask. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem dyadic_nonzero_short_period (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C / (1+t)^k := by
  obtain ⟨C,hC,hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C,by positivity,fun t ht x => ?_⟩
  obtain ⟨hs,hMass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) : ‖dyadicCutoffPoissonRemainder t x h‖ ≤
      (C / (1+t)^k) * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,hh]
    · have hi : (1:ℤ) ≤ |h| := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_pos hpos]; omega
      have h1 : (1:ℝ) ≤ |(h:ℝ)| := by exact_mod_cast hi
      have hbase : 1+t ≤ 1+|t*(h:ℝ)| := by
        rw [abs_mul,abs_of_pos ht]
        simpa only [mul_one] using add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left h1 ht.le)
      simp only [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,if_neg hh,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,mul_one]
      calc
        _ ≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)) :=
          mul_le_mul_of_nonneg_left (hdecay _) ht.le
        _ = (C*t/(1+|t*(h:ℝ)|)^2)/(1+|t*(h:ℝ)|)^k := by
          simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(h:ℝ)|)^2)/(1+t)^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hbase k)
        _ = _ := by ring
  have hn := (hs.mul_left (C/(1+t)^k)).of_nonneg_of_le
    (fun h : ℤ => norm_nonneg (dyadicCutoffPoissonRemainder t x h)) hpoint
  calc
    _ ≤ ∑' h : ℤ, ‖dyadicCutoffPoissonRemainder t x h‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' h : ℤ, (C/(1+t)^k)*poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hpoint (hs.mul_left _)
    _ = (C/(1+t)^k)*∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ (C/(1+t)^k)*2 := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by ring

theorem nonzeroPairContribution_short_period (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → |nonzeroPairContribution M d1 d2 n1 n2| ≤
        C/(1+M/(d1.lcm d2:ℝ))^k := by
  obtain ⟨C,hC,hbound⟩ := dyadic_nonzero_short_period k
  refine ⟨C,hC,fun M hM d1 d2 n1 n2 hd1 hd2 => ?_⟩
  have hL : 0 < (d1.lcm d2:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne'))
  by_cases hc : crtCompatible d1 d2 n1 n2
  · simp only [nonzeroPairContribution,crtNonzeroFrequency,if_pos hc]
    exact (Complex.abs_re_le_norm _).trans (hbound _ (div_pos hM hL) _)
  · simp only [nonzeroPairContribution,crtNonzeroFrequency,if_neg hc,tsum_zero,
      Complex.zero_re,abs_zero]
    positivity

/-- Uniform estimate over all allowed tuples with M/lcm at least U. -/
theorem commonWeightedPairSum_short_period (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M U : ℝ, 0 < M → 0 < U →
      ∀ P D : Finset ℕ, ∀ R S : ℕ, (∀ d ∈ D, 0 < d) →
      ∀ g : ℕ → ℂ, (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
        (∀ q ∈ Icc 1 R, ∀ r1 ∈ Icc 1 S, ∀ r2 ∈ Icc 1 S,
          q*r1 ∈ D → q*r2 ∈ D → keep q r1 r2 →
          U ≤ M/((q*r1).lcm (q*r2):ℝ)) →
        ‖commonWeightedPairSum P D R S g keep (nonzeroPairContribution M)‖ ≤
          (P.card:ℝ)^2 * (R:ℝ)^2 * (S:ℝ)^2 * (C/(1+U)^k) := by
  obtain ⟨C,hC,hpoint⟩ := nonzeroPairContribution_short_period k
  refine ⟨C,hC,fun M U hM hU P D R S hD g hg keep hperiod => ?_⟩
  let B := C/(1+U)^k
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun d1 d2 n1 n2 =>
    if U ≤ M/(d1.lcm d2:ℝ) then nonzeroPairContribution M d1 d2 n1 n2 else 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF (d1 : ℕ) (hd1 : d1 ∈ D) (d2 : ℕ) (hd2 : d2 ∈ D)
      (n1 : ℕ) (_ : n1 ∈ P) (n2 : ℕ) (_ : n2 ∈ P) : |F d1 d2 n1 n2| ≤ B := by
    by_cases hb : U ≤ M/(d1.lcm d2:ℝ)
    · simp only [F,if_pos hb]
      exact (hpoint M hM d1 d2 n1 n2 (hD _ hd1) (hD _ hd2)).trans
        (div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) hb) k))
    · simpa only [F,if_neg hb,abs_zero] using hB
  have he : commonWeightedPairSum P D R S g keep (nonzeroPairContribution M) =
      commonWeightedPairSum P D R S g keep F := by
    unfold commonWeightedPairSum
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro r1 hr1
    apply sum_congr rfl
    intro r2 hr2
    by_cases hm : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
    · simp only [if_pos hm,F,if_pos (hperiod q hq r1 hr1 r2 hr2 hm.1 hm.2.1 hm.2.2)]
    · simp only [if_neg hm]
  rw [he]
  calc
    _ ≤ (P.card:ℝ)^2 * ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S, (q:ℝ)*B :=
      commonWeightedPairSum_norm_le P D R S g keep F (fun _ _ => B) hg
        (fun _ _ => hB) hF
    _ ≤ (P.card:ℝ)^2 * ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S, (R:ℝ)*B := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro q hq
      have hqR : (q:ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hq).2
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right hqR hB
    _ = _ := by simp [B]; ring

#print axioms dyadic_nonzero_short_period
#print axioms nonzeroPairContribution_short_period
#print axioms commonWeightedPairSum_short_period
end TwinH2.Linnik
