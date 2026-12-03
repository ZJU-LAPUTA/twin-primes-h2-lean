import H2LinnikZeroCovariance
import H2CommonGcdWeight

/-!
# The actual complex-weighted common-q zero mode

The coefficient is q*g(r1)*conj(g(r2)), with both original modulus carriers
retained.  An optional modulus-pair predicate can exclude the diagonal.  The
bound is uniform in that predicate and in every bounded complex g.  The scale
factor is M*abs(dyadicCutoffMass), from the same smooth weight as the Poisson
identity; no frequency parameter or extra frequency count occurs here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem primitiveDivisorCharacterEnergy_nonneg (P : Finset ℕ) (q : ℕ) :
    0 ≤ primitiveDivisorCharacterEnergy P q := by
  unfold primitiveDivisorCharacterEnergy
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

def weightedCenteredZeroMode (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
    if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
      (q : ℂ)*(g r1*star (g r2))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P,
          unitCenteredZeroMode M (q*r1) (q*r2) n1 n2) : ℂ)
    else 0

theorem weightedCenteredZeroMode_le {Y a θ M : ℝ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128) (hM : 0 < M)
    (P D : Finset ℕ) (R S : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ))
    (hD : ∀ d ∈ D, (d : ℝ) ≤ Y^θ)
    (g : ℕ → ℂ) (hg : ∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1)
    (keep : ℕ → ℕ → ℕ → Prop) :
    ‖weightedCenteredZeroMode P D R S g keep M‖ ≤
      M*|dyadicCutoffMass| *(1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216) := by
  let E : ℕ → ℝ := fun d => 4*primitiveDivisorCharacterEnergy P d+216
  have hE (d : ℕ) : 0 ≤ E d := by
    have hp := primitiveDivisorCharacterEnergy_nonneg P d
    dsimp only [E]
    positivity
  let K : ℝ := M*|dyadicCutoffMass|
  have hK : 0 ≤ K := mul_nonneg hM.le (abs_nonneg _)
  have hpoint (q r1 r2 : ℕ) (hq : q ∈ Icc 1 R)
      (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ‖if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
          (q : ℂ)*(g r1*star (g r2))*
            ((∑ n1 ∈ P, ∑ n2 ∈ P,
              unitCenteredZeroMode M (q*r1) (q*r2) n1 n2) : ℂ)
        else 0‖ ≤
      K*(((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) := by
    by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
    · rw [if_pos hc]
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      have hr10 : 0 < r1 := (mem_Icc.mp hr1).1
      have hr20 : 0 < r2 := (mem_Icc.mp hr2).1
      have hz := short_prime_unitCenteredZeroMode_sum_le hY ha hθ
        (Nat.mul_pos hq0 hr10) (Nat.mul_pos hq0 hr20)
        (hD _ hc.1) (hD _ hc.2.1) P hP M
      have hl0 : (0:ℝ) ≤ ((q*r1).lcm (q*r2) : ℝ) := Nat.cast_nonneg _
      rw [abs_div, abs_mul, abs_of_pos hM,abs_of_nonneg hl0] at hz
      have hgg : ‖g r1*star (g r2)‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        have hh := mul_le_mul (hg r1 hr1) (hg r2 hr2)
          (norm_nonneg (g r2)) (by norm_num : (0:ℝ) ≤ 1)
        simpa only [one_mul] using hh
      calc
        _ = (q : ℝ)*‖g r1*star (g r2)‖*
            |∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M (q*r1) (q*r2) n1 n2| := by
          simp only [norm_mul, Complex.norm_natCast, ← Complex.ofReal_sum,
            Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (q : ℝ)*
            |∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M (q*r1) (q*r2) n1 n2| := by
          have hh := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgg (Nat.cast_nonneg q))
            (abs_nonneg (∑ n1 ∈ P, ∑ n2 ∈ P,
              unitCenteredZeroMode M (q*r1) (q*r2) n1 n2))
          simpa only [mul_one] using hh
        _ ≤ (q : ℝ)*(K/((q*r1).lcm (q*r2) : ℝ)*E ((q*r1).gcd (q*r2))) :=
          mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg q)
        _ = _ := by ring
    · rw [if_neg hc, norm_zero]
      exact mul_nonneg hK (mul_nonneg (by positivity) (hE _))
  unfold weightedCenteredZeroMode
  calc
    _ ≤ ∑ q ∈ Icc 1 R,
        ‖∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
          if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
            (q : ℂ)*(g r1*star (g r2))*
              ((∑ n1 ∈ P, ∑ n2 ∈ P,
                unitCenteredZeroMode M (q*r1) (q*r2) n1 n2) : ℂ)
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        K*(((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) := by
      apply sum_le_sum
      intro q hq
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro r1 hr1
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum (fun r2 hr2 => hpoint q r1 r2 hq hr1 hr2)
    _ = K*(∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) := by
      simp only [mul_sum]
    _ ≤ K*((1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h)) :=
      mul_le_mul_of_nonneg_left (common_gcd_lcm_sum_le R S E hE) hK
    _ = _ := by dsimp only [K,E]; ring

#print axioms primitiveDivisorCharacterEnergy_nonneg
#print axioms weightedCenteredZeroMode_le
end TwinH2.Linnik
