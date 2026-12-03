import TwinH2PrimeConditions

open Finset Real
open scoped BigOperators

namespace TwinH2.PrimeConditions

/-- The ordinary prime-counting main term counts all primes in the interval. -/
noncomputable def ordinaryDefect (s : Finset ℕ) (q r : ℕ) : ℝ :=
  ((s.filter (fun p => p % q = r % q)).card : ℝ) - (s.card : ℝ) / q.totient

/-- Replacing the ordinary main term by the one restricted to primes coprime to the modulus,
and then imposing auxiliary coprimality, costs at most two explicit corrections. -/
theorem short_prime_two_corrections (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {q d : ℕ}
    (hq : 0 < q) (hd : d ≠ 0) (r : ℕ) :
    |∑ p ∈ s.filter (fun p => p.Coprime d), classDefect q r p| ≤ |ordinaryDefect s q r| +
      (q.primeFactors.card : ℝ) / q.totient + (d.primeFactors.card : ℝ) := by
  classical
  let G : ℝ := ((s.filter (fun p => p.Coprime q)).card : ℝ)
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcount : |G - (s.card : ℝ)| ≤ (q.primeFactors.card : ℝ) := by
    simpa [G] using prime_deletion_bound s hs hq.ne' (fun _ => (1:ℝ)) (by simp)
  have hsum : (∑ p ∈ s, classDefect q r p) =
      ordinaryDefect s q r - (G - s.card) / q.totient := by
    simp only [classDefect, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_boole,
      ordinaryDefect, G]
    ring
  have hsieve := siegelWalfisz_auxiliary s hs hq hd r
  rw [hsum] at hsieve
  refine hsieve.trans (add_le_add ?_ le_rfl)
  apply (abs_sub _ _).trans
  rw [abs_div, abs_of_pos hφ]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hcount hφ.le)

#print axioms short_prime_two_corrections

end TwinH2.PrimeConditions
