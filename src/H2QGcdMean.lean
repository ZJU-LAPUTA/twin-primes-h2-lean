import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryGcdMean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform dyadic gcd averages for the actual Weil completion majorants.
The nonzero numerator may be any integer; no bound on its size is assumed.
The dyadic set includes every integer between ceil(C) and floor(2C). -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 1000000

namespace TwinH2.ReciprocalWeil

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable def dyadicModuli (C : ℝ) : Finset ℕ := Icc ⌈C⌉₊ ⌊2*C⌋₊

theorem sqrt_nat_le_self (n : ℕ) : Real.sqrt (n:ℝ) ≤ (n:ℝ) := by
  apply Real.sqrt_le_self_iff.mpr
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn])
  · right
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1

theorem dyadicModuli_bounds {C : ℝ} {c : ℕ} (hc : c ∈ dyadicModuli C)
    (hC : 1 ≤ C) : C ≤ (c:ℝ) ∧ (c:ℝ) ≤ 2*C := by
  have h := mem_Icc.mp hc
  constructor
  · exact (Nat.le_ceil C).trans (by exact_mod_cast h.1)
  · exact (show (c:ℝ) ≤ (⌊2*C⌋₊:ℝ) by exact_mod_cast h.2).trans
      (Nat.floor_le (by linarith))

theorem dyadicModuli_subset_Ioc {C : ℝ} (hC : 1 ≤ C) :
    dyadicModuli C ⊆ Ioc 0 ⌊2*C⌋₊ := by
  intro c hc
  have hl := (dyadicModuli_bounds hc hC).1
  refine mem_Ioc.mpr ⟨?_,(mem_Icc.mp hc).2⟩
  have hp : (0:ℝ) < c := by linarith
  exact_mod_cast hp

theorem gcd_mean_Ioc {v : ℕ} (hv : v ≠ 0) (N : ℕ) :
    (∑ c ∈ Ioc 0 N, (Nat.gcd c v:ℝ)) ≤ (N:ℝ)*(v.divisors.card:ℝ) := by
  have h : (∑ c ∈ Ioc 0 N, Nat.gcd c v) ≤ N*v.divisors.card := by
    simpa only [Nat.gcd_comm] using sum_gcd_le hv N
  exact_mod_cast h

theorem dyadic_gcd_mean {C : ℝ} {v : ℕ} (hC : 1 ≤ C) (hv : v ≠ 0) :
    (∑ c ∈ dyadicModuli C, (Nat.gcd c v:ℝ)) ≤ 2*C*(v.divisors.card:ℝ) := by
  calc
    _ ≤ ∑ c ∈ Ioc 0 ⌊2*C⌋₊, (Nat.gcd c v:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (dyadicModuli_subset_Ioc hC)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (⌊2*C⌋₊:ℝ)*(v.divisors.card:ℝ) := gcd_mean_Ioc hv _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _)

/-- There is no sqrt(|y|) loss in this uniform gcd average. -/
theorem dyadic_sqrt_gcd_mean {C : ℝ} {v : ℕ} (hC : 1 ≤ C) (hv : v ≠ 0) :
    (∑ c ∈ dyadicModuli C, Real.sqrt (Nat.gcd c v:ℝ)) ≤
      2*C*(v.divisors.card:ℝ) := by
  exact (sum_le_sum (fun c hc => sqrt_nat_le_self (Nat.gcd c v))).trans
    (dyadic_gcd_mean hC hv)

theorem dyadic_sqrt_gcd_int {C : ℝ} (hC : 1 ≤ C) (y : ℤ) (hy : y ≠ 0) :
    (∑ c ∈ dyadicModuli C, Real.sqrt (Nat.gcd c y.natAbs:ℝ)) ≤
      2*C*(y.natAbs.divisors.card:ℝ) := by
  apply dyadic_sqrt_gcd_mean hC
  exact Int.natAbs_ne_zero.mpr hy

/-- The entire c^(1/2) gcd(c,y)^(1/2) Weil envelope, with floor endpoints. -/
theorem dyadic_weil_gcd_mean {C : ℝ} {v : ℕ} (hC : 1 ≤ C) (hv : v ≠ 0) :
    (∑ c ∈ dyadicModuli C, Real.sqrt (c:ℝ)*Real.sqrt (Nat.gcd c v:ℝ)) ≤
      2*C*Real.sqrt (2*C)*(v.divisors.card:ℝ) := by
  calc
    _ ≤ ∑ c ∈ dyadicModuli C, Real.sqrt (2*C)*Real.sqrt (Nat.gcd c v:ℝ) := by
      apply sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (dyadicModuli_bounds hc hC).2) (Real.sqrt_nonneg _)
    _ = Real.sqrt (2*C)*(∑ c ∈ dyadicModuli C, Real.sqrt (Nat.gcd c v:ℝ)) := by
      rw [mul_sum]
    _ ≤ Real.sqrt (2*C)*(2*C*(v.divisors.card:ℝ)) :=
      mul_le_mul_of_nonneg_left (dyadic_sqrt_gcd_mean hC hv) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The zero-frequency Ramanujan majorant is O(B tau(y)), even when C < B. -/
theorem dyadic_ramanujan_gcd_mean {B C : ℝ} {v : ℕ}
    (hB : 0 ≤ B) (hC : 1 ≤ C) (hv : v ≠ 0) :
    (∑ c ∈ dyadicModuli C, (B/(c:ℝ))*(Nat.gcd c v:ℝ)) ≤
      2*B*(v.divisors.card:ℝ) := by
  have hC0 : 0 < C := by linarith
  calc
    _ ≤ ∑ c ∈ dyadicModuli C, (B/C)*(Nat.gcd c v:ℝ) := by
      apply sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hB hC0 (dyadicModuli_bounds hc hC).1)
        (Nat.cast_nonneg _)
    _ = (B/C)*(∑ c ∈ dyadicModuli C, (Nat.gcd c v:ℝ)) := by rw [mul_sum]
    _ ≤ (B/C)*(2*C*(v.divisors.card:ℝ)) :=
      mul_le_mul_of_nonneg_left (dyadic_gcd_mean hC hv) (div_nonneg hB hC0.le)
    _ = _ := by field_simp

end TwinH2.ReciprocalWeil

#print axioms TwinH2.ReciprocalWeil.dyadic_sqrt_gcd_int
#print axioms TwinH2.ReciprocalWeil.dyadic_weil_gcd_mean
#print axioms TwinH2.ReciprocalWeil.dyadic_ramanujan_gcd_mean
