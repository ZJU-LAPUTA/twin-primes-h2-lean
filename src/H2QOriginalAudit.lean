import H2QMassNormalize

/-! Expanded H2 from the frozen website parent.
Parent LF SHA-256: 36040c796300cc58672c005aede48ab1f53e96452d6dbeafb179607fdccf6a7b.
This file checks definitional identity only; it does not assert H2. -/

open Filter Finset Real
open scoped Topology BigOperators

namespace TwinH2.Audit

def FrozenOriginalH2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let S3 := (Icc 32 X).filter (fun p =>
      p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
      (p + 2).primeFactorsList.length = 3 ∧
      ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1)
    (∑ p ∈ S3, (log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ)) ≤
      (1 / 4 : ℝ) * log (log (X : ℝ))

theorem frozen_statement_eq : FrozenOriginalH2 = OMA.R_TwinPrimes_twin_primes_R2.H2 := rfl

end TwinH2.Audit

#print axioms TwinH2.Audit.frozen_statement_eq
