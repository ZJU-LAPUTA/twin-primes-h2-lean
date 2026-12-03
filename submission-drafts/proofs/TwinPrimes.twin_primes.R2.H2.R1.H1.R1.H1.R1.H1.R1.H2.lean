import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate the two longer prime intervals and use the factorization at the prescribed level. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace TwinPrimeBoxPermutation

private theorem filtered_count (A B C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((A.product (B.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card =
    ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, if P (x*y*z) then 1 else 0 := by
  rw [card_eq_sum_ones, sum_filter]
  refine (sum_product' A (B.product C)
    (fun x yz => if P (x*yz.1*yz.2) then (1:ℕ) else 0)).trans ?_
  exact sum_congr rfl fun x _ =>
    sum_product' B C (fun y z => if P (x*y*z) then (1:ℕ) else 0)

private theorem count_first (A B C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((A.product (B.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card =
    ((B.product (A.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card := by
  rw [filtered_count, filtered_count, sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [Nat.mul_comm x y]

private theorem count_last (A B C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((A.product (B.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card =
    ((A.product (C.product B)).filter (fun t => P (t.1*t.2.1*t.2.2))).card := by
  rw [filtered_count, filtered_count]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  rw [Nat.mul_right_comm x y z]

theorem rotation : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro Y a b c d
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  change err Y a b c d = err Y (min b c) a (max b c) d
  have first (i j k : ℝ) : err Y i j k d = err Y j i k d := by
    unfold err box prod
    rw [count_first (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n % d = 2 % d),
      count_first (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n.Coprime d)]
  have last (i j k : ℝ) : err Y i j k d = err Y i k j d := by
    unfold err box prod
    rw [count_last (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n % d = 2 % d),
      count_last (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n.Coprime d)]
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact first a b c
  · rw [min_eq_right h,max_eq_left h]
    exact (last a b c).trans (first a c b)

end TwinPrimeBoxPermutation

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  exact TwinPrimeBoxPermutation.rotation
