import TwinH2LinearSieve

/-! Finite-index version of the existing exact squarefree transfer.
The loss is the cardinality of the constructed family, with no factor rows
introduced by assigning individual moduli to divisors. -/

open Filter Finset Real
open scoped BigOperators

namespace TwinH2.Iwaniec

theorem prime_box_upper_at_finset {ι : Type*} (tags : Finset ι)
    {Y a b c Q U E z main : ℝ} {P H : ℕ} (hY : 0 < Y)
    (hsum : a + b + c = 1) (hU : 0 < U)
    (ha : U ≤ Y ^ a) (hb : U ≤ Y ^ b) (hc : U ≤ Y ^ c)
    (hP : Squarefree P) (hz : ∀ p ∈ P.primeFactors, (p : ℝ) < z)
    (hH : 0 < H) (hHD : H ≤ ⌊Q⌋₊) (weights : ι → ArithmeticFunction ℂ)
    (hwf : ∀ l ∈ tags, WellFactorableOne Q (weights l))
    (hlocal : ∀ w : ArithmeticFunction ℂ, WellFactorableOne Q w →
      ‖∑ d ∈ boxModuli Q, w d * primeBoxDiscrepancy Y a b c d‖ ≤ E)
    (hupper : siftedBoxCount Y a b c P ≤
      ((boxTriples Y a b c).card : ℝ) * main +
        ∑ l ∈ tags, totalBoxRow Y a b c Q P (weights l)) :
    let D := ⌊Q⌋₊
    let M : ℝ := (boxTriples Y a b c).card
    primeShiftBoxCount Y a b c z ≤ M * main + (tags.card : ℝ) *
      (squareSieveRowError D H Y M E +
        M * (((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) * (3 / U))) := by
  let D := ⌊Q⌋₊
  let M : ℝ := (boxTriples Y a b c).card
  let R := squareSieveRowError D H Y M E
  let F := M * (((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) * (3 / U))
  have hs (d : ℕ) (hd : d ∈ boxModuli Q) : 0 < d ∧ d ≤ D :=
    mem_Icc.mp (mem_filter.mp hd).1
  have hmass := box_coprime_loss Y a b c U (boxModuli Q)
    (hH.trans_le hHD) hs hU ha hb hc
  have hrow (l : ι) (hl : l ∈ tags) :
      totalBoxRow Y a b c Q P (weights l) ≤ R + F := by
    apply (total_box_row_le Y a b c (boxModuli Q) P (weights l) (hwf l hl).1.2).trans
    refine add_le_add ?_ hmass
    exact signed_sieve_error hP hH hHD (by positivity) (by norm_num) (boxModuli Q)
      (fun d hd => (hs d hd).1.ne') (fun d hd => (hs d hd).2)
      (weights l) _ (hwf l hl) hlocal
      (fun _ hd hd' => primeBoxDiscrepancy_majorant hY hsum hd hd')
  refine ((prime_shift_box_le_sifted Y a b c z hP.ne_zero hz).trans hupper).trans ?_
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _l ∈ tags, (R + F) := sum_le_sum hrow
    _ = _ := by simp [nsmul_eq_mul, mul_add, R, F, D, M]

end TwinH2.Iwaniec

#print axioms TwinH2.Iwaniec.prime_box_upper_at_finset
