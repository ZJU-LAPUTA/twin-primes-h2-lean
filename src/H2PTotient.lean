import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
An elementary totient bound used to extend the short-prime Siegel--Walfisz
input from small moduli to all moduli.  No analytic distribution theorem is
used in this module.
-/

namespace TwinH2.PrimeConditions

private theorem totient_square_bounds (n : ℕ) :
    (n % 2 = 1 → n ≤ n.totient ^ 2) ∧ n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp]
      have hp1 : 1 ≤ p ^ k := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have hpk : p ^ k ≤ (p ^ k) ^ 2 := by nlinarith
      by_cases hp2 : p = 2
      · subst p
        constructor
        · intro hodd
          simp [pow_succ, Nat.mul_mod] at hodd
        · simp only [Nat.reduceSub, mul_one, pow_succ]
          nlinarith
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
        have hbase : p ≤ (p - 1) ^ 2 := by nlinarith
        have hprod := Nat.mul_le_mul hpk hbase
        have hbound : p ^ (k + 1) ≤ (p ^ k * (p - 1)) ^ 2 := by
          rw [pow_succ]
          nlinarith [hprod]
        exact ⟨fun _ => hbound, by omega⟩
  | coprime m n hm hn hmn ihm ihn =>
    rw [Nat.totient_mul hmn]
    have hoddm (ho : (m * n) % 2 = 1) : m % 2 = 1 := by
      have hlt := Nat.mod_lt m (by omega : 0 < 2)
      by_contra h
      have hz : m % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    have hoddn (ho : (m * n) % 2 = 1) : n % 2 = 1 := by
      have hlt := Nat.mod_lt n (by omega : 0 < 2)
      by_contra h
      have hz : n % 2 = 0 := by omega
      simp [Nat.mul_mod, hz] at ho
    constructor
    · intro ho
      have hprod := Nat.mul_le_mul (ihm.1 (hoddm ho)) (ihn.1 (hoddn ho))
      simpa [mul_pow] using hprod
    · by_cases hm0 : m % 2 = 0
      · have hn1 : n % 2 = 1 := by
          have hlt := Nat.mod_lt n (by omega : 0 < 2)
          by_contra h
          have hn0 : n % 2 = 0 := by omega
          exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < 2)
            (Nat.dvd_of_mod_eq_zero hm0) (Nat.dvd_of_mod_eq_zero hn0) hmn
        have hprod := Nat.mul_le_mul ihm.2 (ihn.1 hn1)
        nlinarith [hprod]
      · have hm1 : m % 2 = 1 := by
          have := Nat.mod_lt m (by omega : 0 < 2)
          omega
        have hprod := Nat.mul_le_mul (ihm.1 hm1) ihn.2
        nlinarith [hprod]

/-- The only exceptional local factor is the prime 2. -/
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (totient_square_bounds n).2

/-- A deliberately coarse bound sufficient for the large-modulus SW tail. -/
theorem reciprocal_totient_le_two_div_sqrt {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) / q.totient ≤ 2 / Real.sqrt q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hqR
  have hbound : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
    exact_mod_cast le_two_totient_sq q
  have hsquare := Real.sq_sqrt hqR.le
  have hroot : Real.sqrt q ≤ 2 * (q.totient : ℝ) := by nlinarith
  exact (div_le_div_iff₀ hφ hs).2 (by simpa using hroot)

#print axioms le_two_totient_sq
#print axioms reciprocal_totient_le_two_div_sqrt

end TwinH2.PrimeConditions
