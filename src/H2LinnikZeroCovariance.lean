import H2PrimeResidueParseval

/-!
# The literal Poisson zero mode is the masked residue covariance

This is the finite bridge from the already proved centered zero-frequency
formula to the common-sequence primitive conductor energy.  The two original
unit masks remain in `unitCenteredZeroMode` until the exact sum is identified.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem unitCenteredZeroMode_expand (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    unitCenteredZeroMode M d1 d2 n1 n2 =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
      ((if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
       (if n1.Coprime d1 then (1 : ℝ) else 0)*
         (if n2.Coprime d2 then (1 : ℝ) else 0)/((d1.gcd d2).totient : ℝ)) := by
  unfold unitCenteredZeroMode centeredZeroMode WCompatible
  by_cases h1 : n1.Coprime d1 <;> by_cases h2 : n2.Coprime d2 <;>
    by_cases h3 : Nat.ModEq (d1.gcd d2) n1 n2
  all_goals
    simp only [Nat.Coprime] at h1 h2 ⊢
    simp [h1,h2,h3]

theorem sum_unitCenteredZeroMode_eq_covariance (P : Finset ℕ) (M : ℝ)
    {d1 d2 : ℕ} (hd1 : 0 < d1) :
    (∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M d1 d2 n1 n2) =
      (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*betaCovariance P (fun _ => 1) d1 d2 := by
  have hc := compatible_beta_sum_eq_residue_products P (fun _ => 1)
    (q := d1) (r := d2) hd1
  simp only [mul_one] at hc
  calc
    _ = (M*dyadicCutoffMass/(d1.lcm d2 : ℝ))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P, if WCompatible d1 d2 n1 n2 then (1 : ℝ) else 0) -
          coprimeMass P (fun _ => 1) d1 * coprimeMass P (fun _ => 1) d2 /
            ((d1.gcd d2).totient : ℝ)) := by
      simp only [unitCenteredZeroMode_expand, coprimeMass, mul_sub, mul_sum,
        sum_sub_distrib, sum_div, sum_mul]
      congr 1
      exact sum_comm
    _ = _ := by
      rw [hc, beta_covariance_identity P (fun _ => 1) hd1]

/-- A finite, uniform estimate for the actual centered zero-mode pair.  The
remaining average of the primitive energy is a separate analytic step. -/
theorem short_prime_unitCenteredZeroMode_sum_le {Y a θ : ℝ} {d1 d2 : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hd1Y : (d1 : ℝ) ≤ Y^θ) (hd2Y : (d2 : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) (M : ℝ) :
    |∑ n1 ∈ P, ∑ n2 ∈ P, unitCenteredZeroMode M d1 d2 n1 n2| ≤
      |M*dyadicCutoffMass/(d1.lcm d2 : ℝ)| *
        (4*primitiveDivisorCharacterEnergy P (d1.gcd d2)+216) := by
  rw [sum_unitCenteredZeroMode_eq_covariance P M hd1, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (short_prime_betaCovariance_le_primitive hY ha hθ hd1 hd2 hd1Y hd2Y P hP)
    (abs_nonneg _)

#print axioms unitCenteredZeroMode_expand
#print axioms sum_unitCenteredZeroMode_eq_covariance
#print axioms short_prime_unitCenteredZeroMode_sum_le
end TwinH2.Linnik
