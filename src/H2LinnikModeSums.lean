import H2LinnikMainMode

/-!
# One finite operator for the three terms of smooth common-q dispersion

The arbitrary complex coefficient, the common q, both modulus carriers, and
an optional modulus-pair restriction are explicit.  The norm lemma pays a
pointwise pair bound with exactly card(P)^2 and the displayed q weight.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

def commonWeightedPairSum (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℂ :=
  ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
    if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
      (q : ℂ)*(g r1*star (g r2))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
    else 0

def smoothPairCorrelation (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  weightedCenteredCorrelation (dyadicCutoffNatSupport M)
    (fun m => scaledDyadicCutoff M m) d1 d2 n1 n2

def nonzeroPairContribution (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re

def principalPairRemainder (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  smoothPairCorrelation M d1 d2 n1 n2 - unitCenteredZeroMode M d1 d2 n1 n2 -
    nonzeroPairContribution M d1 d2 n1 n2

theorem principalPairRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 n1 n2 : ℕ,
      0 < d1 → 0 < d2 → d1.Coprime 2 → d2.Coprime 2 →
      |principalPairRemainder M d1 d2 n1 n2| ≤
      C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
        ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ))) := by
  simpa only [principalPairRemainder,smoothPairCorrelation,nonzeroPairContribution] using
    guarded_centered_zero_mode_uniform

theorem commonWeightedPairSum_norm_le (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    (B : ℕ → ℕ → ℝ) (hg : ∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1)
    (hB : ∀ d1 d2, 0 ≤ B d1 d2)
    (hF : ∀ d1 ∈ D, ∀ d2 ∈ D, ∀ n1 ∈ P, ∀ n2 ∈ P,
      |F d1 d2 n1 n2| ≤ B d1 d2) :
    ‖commonWeightedPairSum P D R S g keep F‖ ≤
      (P.card : ℝ)^2 *
        ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
          (q : ℝ)*B (q*r1) (q*r2) := by
  have hinner (d1 d2 : ℕ) (hd1 : d1 ∈ D) (hd2 : d2 ∈ D) :
      |∑ n1 ∈ P, ∑ n2 ∈ P, F d1 d2 n1 n2| ≤ (P.card : ℝ)^2*B d1 d2 := by
    calc
      _ ≤ ∑ n1 ∈ P, |∑ n2 ∈ P, F d1 d2 n1 n2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n1 ∈ P, ∑ n2 ∈ P, B d1 d2 := by
        apply sum_le_sum
        intro n1 hn1
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum (fun n2 hn2 => hF d1 hd1 d2 hd2 n1 hn1 n2 hn2))
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hpoint (q r1 r2 : ℕ) (hq : q ∈ Icc 1 R)
      (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ‖if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
          (q : ℂ)*(g r1*star (g r2))*
            ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
        else 0‖ ≤
      (P.card : ℝ)^2*((q : ℝ)*B (q*r1) (q*r2)) := by
    by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
    · rw [if_pos hc]
      have hgg : ‖g r1*star (g r2)‖ ≤ 1 := by
        rw [norm_mul,norm_star]
        simpa only [one_mul] using mul_le_mul (hg r1 hr1) (hg r2 hr2)
          (norm_nonneg (g r2)) (by norm_num : (0:ℝ)≤1)
      calc
        _ = (q : ℝ)*‖g r1*star (g r2)‖*
            |∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2| := by
          simp only [← Complex.ofReal_sum,norm_mul,Complex.norm_natCast,
            Complex.norm_real,Real.norm_eq_abs]
        _ ≤ (q : ℝ)*|∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2| := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgg (Nat.cast_nonneg q))
            (abs_nonneg (∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2))
        _ ≤ (q : ℝ)*((P.card : ℝ)^2*B (q*r1) (q*r2)) :=
          mul_le_mul_of_nonneg_left (hinner _ _ hc.1 hc.2.1) (Nat.cast_nonneg q)
        _ = _ := by ring
    · rw [if_neg hc,norm_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg q) (hB _ _))
  unfold commonWeightedPairSum
  calc
    _ ≤ ∑ q ∈ Icc 1 R,
        ‖∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
          if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
            (q : ℂ)*(g r1*star (g r2))*
              ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        (P.card : ℝ)^2*((q : ℝ)*B (q*r1) (q*r2)) := by
      apply sum_le_sum
      intro q hq
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro r1 hr1
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum (fun r2 hr2 => hpoint q r1 r2 hq hr1 hr2)
    _ = _ := by simp only [mul_sum]

theorem commonWeightedPairSum_add (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop)
    (F G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g keep (fun d1 d2 n1 n2 =>
      F d1 d2 n1 n2 + G d1 d2 n1 n2) =
    commonWeightedPairSum P D R S g keep F + commonWeightedPairSum P D R S g keep G := by
  unfold commonWeightedPairSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r1 hr1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r2 hr2
  by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
  · simp only [if_pos hc,sum_add_distrib,Complex.ofReal_add,mul_add]
  · simp only [if_neg hc,add_zero]

#print axioms principalPairRemainder_uniform
#print axioms commonWeightedPairSum_norm_le
#print axioms commonWeightedPairSum_add
end TwinH2.Linnik
