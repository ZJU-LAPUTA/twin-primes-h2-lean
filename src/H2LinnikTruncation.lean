import H2LinnikPoisson
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail

/-! Uniform truncation of the actual common-q CRT Fourier phase.
The constant precedes the scale, moduli, short primes, and cutoff. No
off-diagonal cancellation or distribution estimate is assumed or concluded. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

def crtNonzeroTruncation (M : ℝ) (d1 d2 n1 n2 H : ℕ) : ℂ :=
  ∑ h ∈ Icc (-(H:ℤ)) H, crtNonzeroFrequency M d1 d2 n1 n2 h

theorem crtNonzero_truncation_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 : ℕ, 0 < d1 → 0 < d2 →
      ∀ n1 n2 H : ℕ,
      ‖(∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h) -
          crtNonzeroTruncation M d1 d2 n1 n2 H‖ ≤
        C/(1+(M/(d1.lcm d2:ℝ))*H)^k := by
  obtain ⟨C,hC,hbound⟩ := dyadicPoissonTail_uniform k
  refine ⟨C,hC,fun M hM d1 d2 hd1 hd2 n1 n2 H => ?_⟩
  have ht : 0 < M/(d1.lcm d2:ℝ) :=
    div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne')))
  by_cases hc : crtCompatible d1 d2 n1 n2
  · simp only [crtNonzeroTruncation,crtNonzeroFrequency,if_pos hc]
    rw [dyadicPoissonRemainder_eq_truncation ht,add_sub_cancel_left]
    exact (hbound _ ht _ H).2
  · simp only [crtNonzeroTruncation,crtNonzeroFrequency,if_neg hc,tsum_zero,
      sum_const_zero,sub_zero,norm_zero]
    positivity

/-- Only the RR Fourier series is truncated. All three principal-subtraction
counts are unchanged from the exact Poisson expression. -/
def poissonCenteredTruncatedExpression (M : ℝ) (d1 d2 n1 n2 H : ℕ) : ℝ :=
  poissonCenteredExpression M d1 d2 n1 n2 -
    (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re +
      (crtNonzeroTruncation M d1 d2 n1 n2 H).re

theorem poissonCentered_truncation_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 : ℕ, 0 < d1 → 0 < d2 →
      ∀ n1 n2 H : ℕ,
      |poissonCenteredExpression M d1 d2 n1 n2 -
          poissonCenteredTruncatedExpression M d1 d2 n1 n2 H| ≤
        C/(1+(M/(d1.lcm d2:ℝ))*H)^k := by
  obtain ⟨C,hC,hbound⟩ := crtNonzero_truncation_uniform k
  refine ⟨C,hC,fun M hM d1 d2 hd1 hd2 n1 n2 H => ?_⟩
  have he : poissonCenteredExpression M d1 d2 n1 n2 -
      poissonCenteredTruncatedExpression M d1 d2 n1 n2 H =
      ((∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h) -
        crtNonzeroTruncation M d1 d2 n1 n2 H).re := by
    simp only [poissonCenteredTruncatedExpression,Complex.sub_re]
    ring
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (hbound M hM d1 d2 hd1 hd2 n1 n2 H)

def truncatedSmoothBlockEnergy (P D : Finset ℕ) (R S M : ℝ)
    (g : ℕ → ℂ) (H : ℕ → ℕ → ℕ) : ℝ :=
  (∑ q ∈ factorRange R,
    ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
      if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
        (q:ℂ)*(g t1.2*conj (g t2.2))*
          (poissonCenteredTruncatedExpression M (q*t1.2) (q*t2.2)
            t1.1 t2.1 (H (q*t1.2) (q*t2.2)):ℂ)
      else 0).re

def truncationEnvelope (P D : Finset ℕ) (R S M : ℝ)
    (g : ℕ → ℂ) (H : ℕ → ℕ → ℕ) (k : ℕ) : ℝ :=
  ∑ q ∈ factorRange R,
    ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
      if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
        (q:ℝ)*‖g t1.2‖*‖g t2.2‖ /
          (1+(M/((q*t1.2).lcm (q*t2.2):ℝ))*H (q*t1.2) (q*t2.2))^k
      else 0

/-- One global error bound, with the signed finite Fourier sum untouched. -/
theorem smoothWeightedBlockEnergy_truncation_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ P D : Finset ℕ,
      ∀ R S : ℝ, ∀ g : ℕ → ℂ, ∀ H : ℕ → ℕ → ℕ,
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      |smoothWeightedBlockEnergy P D R S g M - truncatedSmoothBlockEnergy P D R S M g H| ≤
        C*truncationEnvelope P D R S M g H k := by
  obtain ⟨C,hC,hbound⟩ := poissonCentered_truncation_uniform k
  refine ⟨C,hC,fun M hM P D R S g H hD => ?_⟩
  rw [smoothWeightedBlockEnergy_eq_poisson hM P D R S g hD]
  unfold truncatedSmoothBlockEnergy truncationEnvelope
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  simp only [← sum_sub_distrib,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hq
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t1 ht1
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro t2 ht2
  by_cases hc : q*t1.2 ∈ D ∧ q*t2.2 ∈ D
  · simp only [if_pos hc,← mul_sub,norm_mul,Complex.norm_natCast,Complex.norm_conj,
      Complex.norm_real,Real.norm_eq_abs,← Complex.ofReal_sub]
    have hb := hbound M hM (q*t1.2) (q*t2.2)
      (hD _ hc.1).1 (hD _ hc.2).1 t1.1 t2.1 (H (q*t1.2) (q*t2.2))
    have hn : 0 ≤ (q:ℝ)*(‖g t1.2‖*‖g t2.2‖) := by positivity
    exact (mul_le_mul_of_nonneg_left hb hn).trans_eq (by ring)
  · simp only [if_neg hc,sub_self,norm_zero,mul_zero,le_refl]

#print axioms crtNonzero_truncation_uniform
#print axioms poissonCentered_truncation_uniform
#print axioms smoothWeightedBlockEnergy_truncation_uniform
end TwinH2.Linnik
