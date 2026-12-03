import H2PFinite
import Mathlib.Data.Nat.ModEq

/-! Finite arithmetic after preserving the common small modulus in Linnik's
Cauchy--Schwarz step. No exponential-sum estimate is assumed. -/

open TwinH2.PrimeConditions

namespace TwinH2.Dispersion

theorem coprime_of_product_congruent_two {q m n : ℕ}
    (hq : q.Coprime 2) (h : Nat.ModEq q (m*n) 2) :
    m.Coprime q ∧ n.Coprime q := by
  have hp : (m*n).Coprime q := by
    change Nat.gcd (m*n) q = 1
    rw [h.gcd_eq]
    exact hq.symm
  exact Nat.coprime_mul_iff_left.mp hp

/-- The principal subtraction also vanishes on nonunits, because the
actual target residue 2 is a unit at every retained odd modulus. -/
theorem classDefect_eq_zero_of_not_coprime {q k : ℕ}
    (hq : q.Coprime 2) (hk : ¬ k.Coprime q) :
    classDefect q 2 k = 0 := by
  have hmod : ¬ k%q=2%q := by
    intro he
    have hm : Nat.ModEq q k 2 := he
    apply hk
    change Nat.gcd k q = 1
    rw [hm.gcd_eq]
    exact hq.symm
  simp only [classDefect,if_neg hmod,if_neg hk,zero_div,sub_self]

/-- Two progression constraints share q. Cancelling the same long variable
forces the short variables into one common q residue class. -/
theorem common_small_modulus_congruence {q r1 r2 m n1 n2 : ℕ}
    (hq : q.Coprime 2)
    (h1 : Nat.ModEq (q*r1) (m*n1) 2)
    (h2 : Nat.ModEq (q*r2) (m*n2) 2) :
    m.Coprime q ∧ Nat.ModEq q n1 n2 := by
  have h1q : Nat.ModEq q (m*n1) 2 :=
    Nat.ModEq.of_dvd (dvd_mul_right q r1) h1
  have h2q : Nat.ModEq q (m*n2) 2 :=
    Nat.ModEq.of_dvd (dvd_mul_right q r2) h2
  have hm := (coprime_of_product_congruent_two hq h1q).1
  exact ⟨hm,Nat.ModEq.cancel_left_of_coprime hm.symm (h1q.trans h2q.symm)⟩

/-- A signed integer shift retains both orders of n1 and n2 and the diagonal. -/
theorem common_small_modulus_shift {q r1 r2 m n1 n2 : ℕ}
    (hq : q.Coprime 2)
    (h1 : Nat.ModEq (q*r1) (m*n1) 2)
    (h2 : Nat.ModEq (q*r2) (m*n2) 2) :
    m.Coprime q ∧ ∃ ell : ℤ, (n2:ℤ) = (n1:ℤ)+(q:ℤ)*ell := by
  obtain ⟨hm,hn⟩ := common_small_modulus_congruence hq h1 h2
  obtain ⟨ell,hell⟩ := hn.dvd
  exact ⟨hm,ell,by linarith⟩

/-- The difference variable has the actual short length N/q. -/
theorem common_shift_size {N : ℝ} {q n1 n2 : ℕ} {ell : ℤ}
    (hq : 0 < q) (hn1lo : N < (n1:ℝ)) (hn1hi : (n1:ℝ) ≤ 2*N)
    (hn2lo : N < (n2:ℝ)) (hn2hi : (n2:ℝ) ≤ 2*N)
    (he : (n2:ℤ) = (n1:ℤ)+(q:ℤ)*ell) :
    |(ell:ℝ)| < N/(q:ℝ) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have her : (n2:ℝ) = (n1:ℝ)+(q:ℝ)*(ell:ℝ) := by exact_mod_cast he
  have hd : |(n2:ℝ)-(n1:ℝ)| < N :=
    abs_lt.mpr ⟨by linarith,by linarith⟩
  have hh : (n2:ℝ)-(n1:ℝ) = (q:ℝ)*(ell:ℝ) := by linarith
  rw [hh,abs_mul,abs_of_pos hq0] at hd
  exact (lt_div_iff₀ hq0).mpr (by simpa only [mul_comm] using hd)

#print axioms classDefect_eq_zero_of_not_coprime
#print axioms common_small_modulus_shift
#print axioms common_shift_size

end TwinH2.Dispersion
