import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Upper-sieve estimates for ordered prime boxes. -/
-- Credit: @ZJU-LAPUTA
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
noncomputable def boxTriples (Y a b c : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (boxPrimes (Y^a)).product ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
def tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2
end TwinH2
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def siftedBoxCount (Y a b c : ℝ) (P : ℕ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t => (tripleProduct t - 2).Coprime P)).card
noncomputable def primeShiftBoxCount (Y a b c z : ℝ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t =>
    (tripleProduct t - 2).Prime ∧ z ≤ ((tripleProduct t - 2 : ℕ) : ℝ))).card
theorem prime_shift_box_le_sifted (Y a b c z : ℝ) {P : ℕ} (hP : P ≠ 0)
    (hz : ∀ q ∈ P.primeFactors, (q : ℝ) < z) :
    primeShiftBoxCount Y a b c z ≤ siftedBoxCount Y a b c P := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hB, hp, hz'⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨hB, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdiv
  exact (not_lt_of_ge hz') (hz _ (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hP⟩))
private theorem two_le_box_product (Y a b c : ℝ) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boxTriples Y a b c) : 2 ≤ tripleProduct t := by
  obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
  obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
  have hu := (Finset.mem_filter.mp h1).2.2.two_le
  have hv := (Finset.mem_filter.mp h2).2.2.two_le
  have hw := (Finset.mem_filter.mp h3).2.2.two_le
  exact (by decide : 2 ≤ 2*2*2).trans (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw)
theorem prime_box_at_sqrt_level {Y a b c θ : ℝ} (hY : 4 ≤ Y) (hsum : a+b+c = 1) (hθ : θ ≤ 1) :
    (((boxTriples Y a b c).filter (fun t => (tripleProduct t - 2).Prime)).card : ℝ) =
      primeShiftBoxCount Y a b c (Real.sqrt (Y^θ)) := by
  classical
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hQ : Y^θ ≤ Y := by simpa using Real.rpow_le_rpow_of_exponent_le hY1 hθ
  have hroot : Real.sqrt (Y^θ) ≤ Y-2 := by
    apply (Real.sqrt_le_sqrt hQ).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY1)]
  apply congrArg (fun s : Finset (ℕ × ℕ × ℕ) => (s.card : ℝ))
  ext t
  constructor
  · intro ht
    obtain ⟨hB, hp⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hB,hp,?_⟩
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp hB
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    have hbnd (v : ℝ) (p : ℕ) (hv : p ∈ boxPrimes v) : v ≤ (p:ℝ) :=
      (Finset.mem_filter.mp hv).2.1.le
    have hm : Y ≤ (tripleProduct t : ℝ) := by
      have hprod : Y^a*Y^b*Y^c = Y := by
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, hsum, Real.rpow_one]
      rw [← hprod]
      unfold tripleProduct
      push_cast
      exact mul_le_mul (mul_le_mul (hbnd _ _ h1) (hbnd _ _ h2)
        (Real.rpow_nonneg hY0.le _) (Nat.cast_nonneg _)) (hbnd _ _ h3)
        (Real.rpow_nonneg hY0.le _) (by positivity)
    rw [Nat.cast_sub (two_le_box_product Y a b c hB), Nat.cast_ofNat]
    linarith
  · intro ht
    obtain ⟨hB,hp,_⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hB,hp⟩
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
noncomputable def oddSieveProduct (z : ℝ) : ℕ := ∏ p ∈ oddSievePrimes z, p
theorem odd_sieve_product_properties (z : ℝ) :
    Squarefree (oddSieveProduct z) ∧ (oddSieveProduct z).Coprime 2 ∧
      (oddSieveProduct z).primeFactors = oddSievePrimes z := by
  have hprime (p : ℕ) (hp : p ∈ oddSievePrimes z) := (mem_oddSievePrimes.mp hp).1
  constructor
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      (fun p hp => (hprime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime _ hp) (hprime _ hq)).mpr hpq)
  · constructor
    · apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have hmeta := mem_oddSievePrimes.mp hp
      exact (Nat.coprime_primes hmeta.1 Nat.prime_two).mpr (ne_of_gt hmeta.2.1)
    · exact Nat.primeFactors_prod hprime
end TwinH2
end

open Filter Finset Real TwinH2
open scoped Classical Topology BigOperators
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  filter_upwards [eventually_ge_atTop (4:ℝ)] with Y hY
  intro a b c hsum
  let Q := Y^(541/1000:ℝ)
  have hP := odd_sieve_product_properties (sqrt Q)
  have hz : ∀ q ∈ (oddSieveProduct (sqrt Q)).primeFactors, (q:ℝ)<sqrt Q := by
    intro q hq
    rw [hP.2.2] at hq
    exact (mem_oddSievePrimes.mp hq).2.2
  exact (prime_box_at_sqrt_level hY hsum (θ:=541/1000) (by norm_num)).le.trans
    (prime_shift_box_le_sifted Y a b c (sqrt Q) hP.1.ne_zero hz)
