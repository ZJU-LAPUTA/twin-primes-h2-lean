import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil

/-!
# Literal Kloosterman statements available to the H2 project

The source proof is vendored, with Apache-2.0 attribution, from
https://github.com/subfish-zhou/goldbach-lean
commit 9d4c3a4010d42aedd9e7231bf94386019cfffccc.

These declarations expose finite sums directly, so that the exported theorem
types can be checked independently of the vendor's descriptive names.
They prove individual complete sums and incomplete reciprocal sums.
They do not assert the signed mixed distribution estimate needed by H2.
-/

open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Kloosterman

/-- All positive moduli, arbitrary frequencies, with the actual gcd factor. -/
theorem complete_weil_literal (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖∑ u : ZMod q, if IsUnit u then
      ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  rw [← completeKloosterman_eq]
  exact completeKloosterman_weil_zmod q m d

/-- The prime-modulus square-root bound, including the prime two. -/
theorem prime_weil_literal (p : ℕ) [Fact p.Prime] (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖∑ u : ZMod p, if IsUnit u then
      ZMod.stdAddChar ((a : ZMod p) * u + (d : ZMod p) * u⁻¹) else 0‖ ≤
      2 * Real.sqrt (p : ℝ) := by
  rw [← completeKloosterman_eq]
  exact completeKloosterman_prime_primitive_weil p a d hprimitive

/-- One constant for all moduli, signed frequencies, and short real intervals. -/
theorem reciprocal_interval_literal {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
      X ≤ Y → Y - X ≤ q →
      ‖∑ u ∈ Ioc ⌊X⌋ ⌊Y⌋, if IsUnit (u : ZMod q) then
        ZMod.stdAddChar ((d : ZMod q) * (u : ZMod q)⁻¹) else 0‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  simpa only [reciprocalInterval, reciprocalPhase] using reciprocalInterval_fouvry hε

#print axioms complete_weil_literal
#print axioms prime_weil_literal
#print axioms reciprocal_interval_literal

end TwinH2.Kloosterman
