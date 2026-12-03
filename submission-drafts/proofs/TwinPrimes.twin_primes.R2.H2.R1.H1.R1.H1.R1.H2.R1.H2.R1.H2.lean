import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! A rational finite prime-product certificate for the odd-prime sieve. -/
-- Credit: @ZJU-LAPUTA
section
open Filter Finset Real Asymptotics
open scoped BigOperators Topology Classical
namespace EulerDensity
noncomputable def primesUpTo (n : ℕ) := (Ioc 0 n).filter Nat.Prime
theorem mem_primesUpTo {p n : ℕ} : p ∈ primesUpTo n ↔ p.Prime ∧ p ≤ n := by
  simp only [primesUpTo, mem_filter, mem_Ioc]
  constructor
  · exact fun h => ⟨h.2, h.1.2⟩
  · exact fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩
noncomputable def primeProduct (n : ℕ) : ℝ := ∏ p ∈ primesUpTo n, (1 - 1 / (p : ℝ))
theorem primeProduct_pos (n : ℕ) : 0 < primeProduct n := by
  refine prod_pos fun p hp => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp1)).mpr hp1)
theorem odd_linear_product_factorization (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, (1 - 1 / ((p:ℝ)-1))) =
      (∏ p ∈ S, (1 - 1 / (p:ℝ))) * (∏ p ∈ S, (1 - 1 / ((p:ℝ)-1)^2)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (2:ℝ) < p := by exact_mod_cast hS p hp
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp [h₀,h₁]
  <;> ring
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
noncomputable def oddDensity (z : ℝ) : ℝ :=
  ∏ p ∈ oddSievePrimes z, (1 - 1 / ((p : ℝ) - 1))
private theorem odd_factor_bounds_sharp {p : ℕ} (hp : 2 < p) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)),
    sub_le_self _ (div_nonneg (by norm_num) hd.le)⟩
private theorem twin_factor_bounds_sharp (p : ℕ) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧
      1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
  by_cases hp : p = 1
  · simp [hp]
  have hd : 1 ≤ ((p : ℝ) - 1) ^ 2 := by
    by_cases hz : p = 0
    · norm_num [hz]
    have hnat : 2 ≤ p := by omega
    have hreal : (2 : ℝ) ≤ p := by exact_mod_cast hnat
    nlinarith
  have hd0 : 0 < ((p : ℝ) - 1) ^ 2 := zero_lt_one.trans_le hd
  exact ⟨sub_nonneg.mpr ((div_le_one hd0).mpr hd), sub_le_self _ (by positivity)⟩
theorem oddDensity_le_mertens_product_of_finite_bound
    {T : Finset ℕ} {B : ℝ} {n : ℕ} {z : ℝ}
    (hn : 2 ≤ n) (hT : ∀ p ∈ T, p.Prime ∧ 2 < p ∧ p ≤ n)
    (hTprod : (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ B)
    (hnz : (n : ℝ) < z) :
    oddDensity z ≤ 2 * B * primeProduct n := by
  classical
  let S := (primesUpTo n).erase 2
  have hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ n := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.mp hp
    obtain ⟨hprime, hpn⟩ := mem_primesUpTo.mp hp
    exact ⟨hprime, by have := hprime.two_le; omega, hpn⟩
  have hSP : S ⊆ oddSievePrimes z := by
    intro p hp
    exact mem_oddSievePrimes.mpr ⟨(hS p hp).1, (hS p hp).2.1,
      (by exact_mod_cast (hS p hp).2.2 : (p : ℝ) ≤ n).trans_lt hnz⟩
  have h2 : 2 ∈ primesUpTo n := mem_primesUpTo.mpr ⟨Nat.prime_two, hn⟩
  have hprod := prod_erase_mul (primesUpTo n) (fun p : ℕ => 1 - 1 / (p : ℝ)) h2
  have hbase : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = 2 * primeProduct n := by
    change (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (1 - 1 / (2 : ℝ)) =
      primeProduct n at hprod
    linarith
  have hTS : T ⊆ S := by
    intro p hp
    exact mem_erase.mpr ⟨(by have := (hT p hp).2.1; omega),
      mem_primesUpTo.mpr ⟨(hT p hp).1, (hT p hp).2.2⟩⟩
  have htwin : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ B :=
    (prod_le_prod_of_subset_of_le_one hTS
      (fun p _ => (twin_factor_bounds_sharp p).1)
      (fun p _ _ => (twin_factor_bounds_sharp p).2)).trans hTprod
  calc
    _ ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) :=
      prod_le_prod_of_subset_of_le_one hSP
        (fun p hp => (odd_factor_bounds_sharp (mem_oddSievePrimes.mp hp).2.1).1)
        (fun p hp _ => (odd_factor_bounds_sharp (mem_oddSievePrimes.mp hp).2.1).2)
    _ = (2 * primeProduct n) *
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [odd_linear_product_factorization S (fun p hp => (hS p hp).2.1), hbase]
    _ ≤ (2 * primeProduct n) * B :=
      mul_le_mul_of_nonneg_left htwin (mul_nonneg (by norm_num) (primeProduct_pos n).le)
    _ = _ := by ring
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def tighterOddPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem tighterOddPrimes_conditions :
    ∀ p ∈ tighterOddPrimes, p.Prime ∧ 2 < p ∧ p ≤ 641 := by
  norm_num [tighterOddPrimes]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem tighterOddPrimes_product_le :
    (∏ p ∈ tighterOddPrimes, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      (6603 / 10000 : ℝ) := by
  norm_num [tighterOddPrimes]
theorem oddDensity_le_mertens_product_tighter {n : ℕ} {z : ℝ}
    (hn : 641 ≤ n) (hnz : (n : ℝ) < z) :
    oddDensity z ≤ 2 * (6603 / 10000 : ℝ) * primeProduct n :=
  oddDensity_le_mertens_product_of_finite_bound (by omega)
    (fun p hp => ⟨(tighterOddPrimes_conditions p hp).1,
      (tighterOddPrimes_conditions p hp).2.1,
      (tighterOddPrimes_conditions p hp).2.2.trans hn⟩)
    tighterOddPrimes_product_le hnz

end EulerDensity
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n z hn hnz
  exact EulerDensity.oddDensity_le_mertens_product_tighter hn hnz
