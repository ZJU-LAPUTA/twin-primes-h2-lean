import H2LinnikWeighted

/-!
# The finite common-q gcd/lcm weight

For a nonnegative function of the actual gcd, the two complementary factors
cost only two harmonic sums.  The proof includes the gcd as one term of a
nonnegative common-divisor sum, so no coprimality restriction is silently
dropped from an equality.

The multiples reindexing proof follows the elementary `sum_bij` construction
in Goldbach Lean's DirectConductorWeight.lean, fixed commit
9d4c3a4010d42aedd9e7231bf94386019cfffccc (Apache-2.0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace TwinH2.Linnik

def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)

theorem commonHarmonic_nonneg (S : ℕ) : 0 ≤ commonHarmonic S := by
  exact sum_nonneg (fun _ _ => by positivity)

theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity

theorem common_lcm_weight {q r1 r2 : ℕ}
    (hq : 0 < q) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    (q : ℝ)/((q*r1).lcm (q*r2) : ℝ) =
      (r1.gcd r2 : ℝ)/((r1 : ℝ)*r2) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hr10 : (r1 : ℝ) ≠ 0 := by positivity
  have hr20 : (r2 : ℝ) ≠ 0 := by positivity
  have hl0 : (r1.lcm r2 : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero hr1.ne' hr2.ne'
  have hm : (r1.gcd r2 : ℝ)*(r1.lcm r2 : ℝ) = (r1 : ℝ)*r2 := by
    exact_mod_cast Nat.gcd_mul_lcm r1 r2
  rw [Nat.lcm_mul_left]
  push_cast
  field_simp
  nlinarith [hm]

theorem common_gcd_pair_weight_le (q S : ℕ) (hq : 0 < q)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (commonHarmonic S)^2 * ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) := by
  have hpoint (r1 r2 : ℕ) (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2)) ≤
      ∑ h ∈ Icc 1 S, if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
    have hp1 : 0 < r1 := (mem_Icc.mp hr1).1
    have hp2 : 0 < r2 := (mem_Icc.mp hr2).1
    have hg : r1.gcd r2 ∈ Icc 1 S := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left r2 hp1,
        (Nat.gcd_le_left r2 hp1).trans (mem_Icc.mp hr1).2⟩
    have hs := single_le_sum (s := Icc 1 S)
      (f := fun h => if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0)
      (fun h hh => by have he := hE (q*h); split_ifs <;> positivity) hg
    rw [if_pos ⟨Nat.gcd_dvd_left r1 r2, Nat.gcd_dvd_right r1 r2⟩] at hs
    rw [common_lcm_weight hq hp1 hp2, Nat.gcd_mul_left]
    calc
      _ = (r1.gcd r2 : ℝ)*E (q*(r1.gcd r2))/((r1 : ℝ)*r2) := by ring
      _ ≤ _ := hs
  calc
    _ ≤ ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S, ∑ h ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      exact sum_le_sum (fun r1 hr1 => sum_le_sum (fun r2 hr2 => hpoint r1 r2 hr1 hr2))
    _ = ∑ h ∈ Icc 1 S, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      calc
        _ = ∑ r1 ∈ Icc 1 S, ∑ h ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
            if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
          apply sum_congr rfl
          intro r1 hr1
          exact sum_comm
        _ = _ := sum_comm
    _ = ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*
        (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0)^2 := by
      apply sum_congr rfl
      intro h hh
      rw [pow_two, sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro r1 hr1
      apply sum_congr rfl
      intro r2 hr2
      by_cases h1 : h ∣ r1 <;> by_cases h2 : h ∣ r2 <;>
        simp only [h1, h2, true_and, false_and, and_false, if_true, if_false,
          mul_zero, zero_mul, div_eq_mul_inv, mul_inv_rev] <;> ring
    _ ≤ ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*(commonHarmonic S/(h : ℝ))^2 := by
      apply sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (hE _))
      have hnon : 0 ≤ ∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0 := by
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      simpa only [pow_two] using mul_self_le_mul_self hnon
        (sum_one_div_multiples_le S h (mem_Icc.mp hh).1)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      have hh0 : (h : ℝ) ≠ 0 := by
        have hp : 0 < h := (mem_Icc.mp hh).1
        exact_mod_cast hp.ne'
      field_simp <;> ring

/-- The complete common-q lcm sum, with an arbitrary nonnegative gcd
energy and no squarefree or pairwise-coprimality hypotheses. -/
theorem common_gcd_lcm_sum_le (R S : ℕ) (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h) := by
  have hH := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  have hH2 : (commonHarmonic S)^2 ≤ (1+Real.log (S : ℝ))^2 := by
    simpa only [commonHarmonic, pow_two] using
      mul_self_le_mul_self (commonHarmonic_nonneg S) hH
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (commonHarmonic S)^2 *
        ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) :=
      sum_le_sum (fun q hq => common_gcd_pair_weight_le q S (mem_Icc.mp hq).1 E hE)
    _ = (commonHarmonic S)^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h) := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro h hh
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH2 (by
      exact sum_nonneg (fun h hh => mul_nonneg (by positivity)
        (sum_nonneg (fun q hq => hE _))))

#print axioms sum_one_div_multiples_eq
#print axioms common_lcm_weight
#print axioms common_gcd_pair_weight_le
#print axioms common_gcd_lcm_sum_le
end TwinH2.Linnik
