import H2SplitWebsiteSolution

open Filter Finset Real
open scoped BigOperators

/-- Literal statement retrieved from the problem's JSON API. -/
theorem H2ExactStatementAudit :
    ∀ᶠ X : ℕ in atTop,
        let S3 := (Icc 32 X).filter (fun p =>
          p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
          (p + 2).primeFactorsList.length = 3 ∧
          ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1)
        (∑ p ∈ S3, (log (p : ℝ) / (p : ℝ)) * (1 / 2 : ℝ)) ≤
          (1 / 4 : ℝ) * log (log (X : ℝ)) :=
  OMA.solution

#print axioms H2ExactStatementAudit

