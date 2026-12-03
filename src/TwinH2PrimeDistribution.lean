import Solution
import Mathlib.Tactic

open Finset Real
open scoped BigOperators

namespace TwinH2.PrimeConditions

private theorem residue_discrepancy_le {x : ℝ} {q : ℕ} (hq : 0 < q) (a : (ZMod q)ˣ) :
    BombieriVinogradov.primeDiscrepancy x q a ≤ BombieriVinogradov.maxPrimeDiscrepancy x q := by
  letI : NeZero q := ⟨hq.ne'⟩
  exact le_ciSup (Set.finite_range (BombieriVinogradov.primeDiscrepancy x q)).bddAbove a

private theorem residue_max_nonneg (x : ℝ) (q : ℕ) (hq : 0 < q) :
    0 ≤ BombieriVinogradov.maxPrimeDiscrepancy x q :=
  (abs_nonneg _).trans (residue_discrepancy_le hq 1)

/-- Uniform endpoint bound for every short-prime residue class in the stated modulus range. -/
theorem prime_residue_endpoint {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ x ^ (1/3 : ℝ) →
      ∀ a : (ZMod q)ˣ, BombieriVinogradov.primeDiscrepancy x q a ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, h⟩ := (BombieriVinogradov.statement_iff_average.mp
    BombieriVinogradov.bombieriVinogradov) (1/3 : ℝ) (by norm_num) A hA
  refine ⟨C, hC, ?_⟩
  intro x hx q hq hbound a
  have hmem : q ∈ Icc (1:ℕ) ⌊x^(1/3 : ℝ)⌋₊ := Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hbound⟩
  calc
    _ ≤ BombieriVinogradov.maxPrimeDiscrepancy x q := residue_discrepancy_le hq a
    _ ≤ BombieriVinogradov.averagePrimeDiscrepancy x (1/3) := by
      apply Finset.single_le_sum _ hmem
      exact fun i hi => residue_max_nonneg x i (Finset.mem_Icc.mp hi).1
    _ ≤ _ := h x hx

/-- The two endpoint estimates for (N,2N] use the same constant for every modulus and residue. -/
theorem prime_residue_dyadic {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 3 ≤ N → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ N ^ (1/3 : ℝ) →
      ∀ a : (ZMod q)ˣ,
        |((Real.primeCountingZMod (2*N) q a : ℝ) - Real.primeCountingZMod N q a) -
          (BombieriVinogradov.primeCounting (2*N) - BombieriVinogradov.primeCounting N) / q.totient| ≤
          C * N / (Real.log N)^A := by
  obtain ⟨C, hC, h⟩ := prime_residue_endpoint hA
  refine ⟨3*C, by positivity, ?_⟩
  intro N hN q hq hqN a
  have h0 : 0 ≤ N := by linarith
  have h2 : N ≤ 2*N := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog2 : Real.log N ≤ Real.log (2*N) := Real.log_le_log (by linarith) h2
  have hpow := Real.rpow_le_rpow hlog.le hlog2 (show 0 ≤ A by linarith)
  have hone := h N hN q hq hqN a
  have htwo := h (2*N) (by linarith) q hq
    (hqN.trans (Real.rpow_le_rpow h0 h2 (by norm_num))) a
  let e := fun x : ℝ => (Real.primeCountingZMod x q a : ℝ) - BombieriVinogradov.primeCounting x / q.totient
  change |e N| ≤ _ at hone
  change |e (2*N)| ≤ _ at htwo
  calc
    _ = |e (2*N) - e N| := by congr 1; dsimp [e]; ring
    _ ≤ |e (2*N)| + |e N| := abs_sub _ _
    _ ≤ C * (2*N) / (Real.log (2*N))^A + C*N/(Real.log N)^A := add_le_add htwo hone
    _ ≤ C * (2*N) / (Real.log N)^A + C*N/(Real.log N)^A := by
      gcongr
    _ = _ := by ring

#print axioms prime_residue_dyadic

end TwinH2.PrimeConditions
