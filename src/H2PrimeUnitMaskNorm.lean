import H2PrimeUnitMask

/-! The unit mask is a fixed-size perturbation of any bounded sum over the
short primes. The conclusion is uniform in the function and modulus. -/

open Finset Real
open scoped BigOperators Classical

namespace TwinH2.PrimeConditions

theorem short_prime_unit_mask_norm_le_six {Y a θ : ℝ} {d : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ))
    (F : ℕ → ℂ) (hF : ∀ p ∈ P, ‖F p‖ ≤ 1) :
    ‖(∑ p ∈ P,F p) - (∑ p ∈ P.filter (fun p => p.Coprime d),F p)‖ ≤ 6 := by
  have hpart : (∑ p ∈ P,F p) =
      (∑ p ∈ P.filter (fun p => p.Coprime d),F p) +
      (∑ p ∈ P.filter (fun p => ¬p.Coprime d),F p) := by
    simp only [sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases h : p.Coprime d <;> simp [h]
  rw [hpart,add_sub_cancel_left]
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => ¬p.Coprime d),‖F p‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ P.filter (fun p => ¬p.Coprime d),(1:ℝ) :=
      sum_le_sum (fun p hp => hF p (mem_filter.mp hp).1)
    _ = ((P.filter (fun p => ¬p.Coprime d)).card : ℝ) := by simp
    _ ≤ 6 := by
      exact_mod_cast short_prime_nonunit_card_le_six hY ha hθ hd hdY P hP

#print axioms short_prime_unit_mask_norm_le_six

end TwinH2.PrimeConditions
