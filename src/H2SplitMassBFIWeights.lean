import H2SplitMassBFIGcd
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge

/-! The two denominator weights in the finite BFI mean. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace TwinH2.BFISection8

/-- The inner first moment over the three remaining integer indices. -/
theorem determinant_fiber (a : ℤ) (ha : a ≠ 0) (K H j b : ℕ)
    (hj : 0 < j) (hb : 0 < b) :
    (∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
      sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ)) ≤
      (a.natAbs : ℝ)*(j.gcd b : ℝ)*((K : ℝ)*((j*b).divisors.card : ℝ))*
        ((H : ℝ)*(j.divisors.card : ℝ))*((H : ℝ)*(b.divisors.card : ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        (a.natAbs : ℝ)*(j.gcd b : ℝ)*(k.gcd (j*b) : ℝ)*(h.gcd j : ℝ)*(l.gcd b : ℝ) := by
      gcongr with k _ h _ l _
      exact determinant_sqrt_gcd a ha k h l j b hj hb
    _ = (a.natAbs : ℝ)*(j.gcd b : ℝ)*(∑ k ∈ Icc 1 K, (k.gcd (j*b) : ℝ))*
        (∑ h ∈ Icc 1 H, (h.gcd j : ℝ))*(∑ l ∈ Icc 1 H, (l.gcd b : ℝ)) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ ≤ _ := by
      gcongr
      · exact gcd_row_Icc K _ (Nat.mul_pos hj hb)
      · exact gcd_row_Icc H _ hj
      · exact gcd_row_Icc H _ hb

private theorem inv_sqrt_product {j b : ℕ} (hj : 0 < j) (hb : 0 < b) :
    1/sqrt ((j*b : ℕ) : ℝ) ≤ 1/(j : ℝ)+1/(b : ℝ) := by
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmin {u v : ℕ} (hu : 0 < (u : ℝ)) (huv : u ≤ v) :
      1/sqrt ((u*v : ℕ) : ℝ) ≤ 1/(u : ℝ) := by
    apply one_div_le_one_div_of_le hu
    rw [Nat.cast_mul]
    calc (u : ℝ) = sqrt ((u : ℝ)*(u : ℝ)) := (Real.sqrt_mul_self hu.le).symm
         _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) hu.le)
  rcases le_total j b with h | h
  · exact (hmin hj' h).trans (le_add_of_nonneg_right (by positivity))
  · rw [Nat.mul_comm]
    exact (hmin hb' h).trans (le_add_of_nonneg_left (by positivity))

/-- Inverting sqrt(j*b) saves two powers of J after summation.
The sole extra harmonic sum is over a single integer denominator. -/
theorem denominator_weight_bounds (J : ℕ) (T : ℝ) (hJ : 0 < J) (hT : 1 ≤ T)
    (hdiv : ∀ j ∈ Icc 1 J, (j.divisors.card : ℝ) ≤ T) (hlog : 1+log J ≤ T) :
    (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)*sqrt ((j*b : ℕ) : ℝ)) ≤
        2*T^2*(J : ℝ)^3 ∧
    (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)/sqrt ((j*b : ℕ) : ℝ)) ≤
        2*T^2*(J : ℝ) := by
  have hT₀ : 0 ≤ T := by linarith
  have hrow (j : ℕ) (hj : j ∈ Icc 1 J) : (∑ b ∈ Icc 1 J, (j.gcd b : ℝ)) ≤ J*T := by
    have r := (gcd_row_Icc J j (mem_Icc.mp hj).1).trans
      (mul_le_mul_of_nonneg_left (hdiv j hj) (Nat.cast_nonneg _))
    simpa only [Nat.gcd_comm] using r
  have hj' : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hone : T ≤ 2*T^2 := by nlinarith only [mul_nonneg hT₀ (sub_nonneg.mpr hT), hT₀]
  constructor
  · calc
      _ ≤ ∑ j ∈ Icc 1 J, (∑ b ∈ Icc 1 J, (j.gcd b : ℝ))*(J : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [sum_mul]
        apply sum_le_sum
        intro b hb
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.sqrt_le_iff.mpr
        refine ⟨hj',?_⟩
        rw [Nat.cast_mul,sq]
        exact mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp hj).2)
          (Nat.cast_le.mpr (mem_Icc.mp hb).2) (Nat.cast_nonneg _) hj'
      _ ≤ ∑ _j ∈ Icc 1 J, (J*T)*(J : ℝ) := by
        exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hrow j hj) hj')
      _ = T*(J : ℝ)^3 := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hone (by positivity)
  · have hs : (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (1/(j : ℝ))*(j.gcd b : ℝ)) ≤
        J*T*T := by
      calc
        _ ≤ ∑ j ∈ Icc 1 J, (1/(j : ℝ))*(J*T) := by
          apply sum_le_sum
          intro j hj
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow j hj) (by positivity)
        _ = (∑ j ∈ Icc 1 J, 1/(j : ℝ))*(J*T) := (sum_mul ..).symm
        _ ≤ T*(J*T) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hj' hT₀)
          apply le_trans _ hlog
          simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log J
        _ = _ := by ring
    have hs' : (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (1/(b : ℝ))*(j.gcd b : ℝ)) ≤
        J*T*T := by
      rw [sum_comm]
      simpa only [Nat.gcd_comm] using hs
    calc
      _ ≤ ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J,
          ((1/(j : ℝ))*(j.gcd b : ℝ)+(1/(b : ℝ))*(j.gcd b : ℝ)) := by
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro b hb
        calc _ = (1/sqrt ((j*b : ℕ) : ℝ))*(j.gcd b : ℝ) := by ring
             _ ≤ _ := by
               rw [← add_mul]
               exact mul_le_mul_of_nonneg_right
                 (inv_sqrt_product (mem_Icc.mp hj).1 (mem_Icc.mp hb).1) (Nat.cast_nonneg _)
      _ ≤ J*T*T+J*T*T := by simpa only [sum_add_distrib] using add_le_add hs hs'
      _ = _ := by ring

#print axioms determinant_fiber
#print axioms denominator_weight_bounds

end TwinH2.BFISection8
