import TwinH2FixedSplit

/-! Finite cost of an actual Dirichlet convolution of bounded weights.
The number of factorizations is paid by the divisor function, never by the
length of one of the factor ranges. -/

open Finset Filter
open scoped BigOperators Classical

namespace TwinH2.Dispersion

theorem divisorsAntidiagonal_card_eq (d : ℕ) :
    d.divisorsAntidiagonal.card = d.divisors.card := by
  rw [← Nat.map_div_right_divisors,Finset.card_map]

theorem orderOne_convolution_norm_le_tau {R S : ℝ}
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g)
    (d : ℕ) : ‖(f*g) d‖ ≤ (d.divisors.card:ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  calc
    _ ≤ ∑ t ∈ d.divisorsAntidiagonal, ‖f t.1*g t.2‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ d.divisorsAntidiagonal, (1:ℝ) := by
      apply sum_le_sum
      intro t ht
      rw [norm_mul]
      exact (mul_le_mul (hf.2 t.1) (hg.2 t.2) (norm_nonneg _) zero_le_one).trans_eq
        (mul_one 1)
    _ = _ := by simp [divisorsAntidiagonal_card_eq]

theorem convolution_error_norm_le_tau (T : Finset ℕ) (E : ℕ → ℂ)
    {R S : ℝ} {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ T, (f*g) d*E d‖ ≤ ∑ d ∈ T, (d.divisors.card:ℝ)*‖E d‖ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (orderOne_convolution_norm_le_tau hf hg d)
    (norm_nonneg _)

theorem rectangle_error_norm_le_tau (Q R S : ℝ)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g)
    (E : ℕ → ℂ) :
    ‖∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
      (f t.1*g t.2)*E (t.1*t.2)‖ ≤
        ∑ d ∈ boxModuli Q, (d.divisors.card:ℝ)*‖E d‖ := by
  rw [← convolution_rectangle Q R S hf hg E]
  exact convolution_error_norm_le_tau _ _ hf hg

#print axioms orderOne_convolution_norm_le_tau
#print axioms rectangle_error_norm_le_tau

end TwinH2.Dispersion
