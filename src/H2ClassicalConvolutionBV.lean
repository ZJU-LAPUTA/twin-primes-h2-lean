import H2ClassicalPayment

/-!
# An unconditional ordinary value-convolution Bombieri--Vinogradov bound

The long factor is an arbitrary bounded complex sequence of length at most
4 Y^(1-c). The other factor is the literal prime indicator on (Y^c,2 Y^c].
The constant and threshold precede c, the sequence, and its length.

This theorem stops at Y^(1/2-eps). It does not assert FixedSplitBoxEstimate
at 73/128, and it contains no unproved distribution hypothesis.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical

namespace TwinH2.CharacterBilinear

theorem uniform_prime_convolution_bv {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1 / 2 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ c : ℝ, (39 / 100 : ℝ) ≤ c → c ≤ (61 / 100 : ℝ) →
      ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) →
      ∀ M : ℕ, (M : ℝ) ≤ 4 * Y ^ (1 - c) →
      nonprincipalMean a (setCoefficient (TwinH2.boxPrimes (Y ^ c)))
        M ⌊2 * Y ^ c⌋₊ ⌊Y ^ ((1 / 2 : ℝ) - eps)⌋₊ ≤
        K * Y / (Real.log Y) ^ A := by
  obtain ⟨C, hC, he⟩ := box_nonprincipalMean_bound
    (D := 2 * A + 8) (B := A + 4) (by positivity) (by positivity)
  refine ⟨16 * C + 11248, by positivity, ?_⟩
  filter_upwards [he, eventually_classical_payments hA heps heps1] with Y hfinite hpay
  rcases hpay with ⟨hY, hL2, hpay1, hpay2, hpay3, hpay4⟩
  intro c hc0 hc1 a ha M hM
  let R : ℕ := ⌊(Real.log Y) ^ (A + 4)⌋₊
  let Q : ℕ := ⌊Y ^ ((1 / 2 : ℝ) - eps)⌋₊
  obtain ⟨hRpos, hRlo, hRhi⟩ := log_floor_cutoff hL2 hA
  have hRQ : R ≤ Q := Nat.floor_mono hpay1
  have hQpos : 1 ≤ Q := hRpos.trans hRQ
  have hY0 : 0 < Y := by linarith
  have hQpow : (Q : ℝ) ≤ Y ^ ((1 / 2 : ℝ) - eps) := Nat.floor_le (by positivity)
  have hQhalf : (Q : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
    apply hQpow.trans
    exact Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hm := hfinite c hc0 a 1 zero_le_one ha M Q R hRpos hRQ hQhalf hRhi
  simp only [mul_one] at hm
  obtain ⟨hMN, hM61, hN61⟩ := box_length_geometry hY.le hc0 hc1 hM
  have ht := tailMajorant_le_classical a (TwinH2.boxPrimes (Y ^ c))
    M ⌊2 * Y ^ c⌋₊ R Q hY0 hQpos ha hMN hM61 hN61
  apply hm.trans
  calc
    _ ≤ (1 + Real.log Q) ^ 2 *
      ((R : ℝ) * ((M : ℝ) * (C * Y ^ c / (Real.log Y) ^ (2 * A + 8) + 1)) +
        (648 * Y / (R : ℝ) + 432 * Y ^ (161 / 200 : ℝ) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) (sq_nonneg _)
    _ ≤ _ := classical_scalar_bound hA hC.le heps hY hL2 hc0 hM hQpos hRpos
      hQpow hRlo hRhi hpay2 hpay3 hpay4

/-- The same mean controls any independently selected reduced residue at
 each modulus. Principal characters have already been removed exactly. -/
theorem sum_value_defects_le_mean (a b : ℕ → ℂ) (M N Q : ℕ)
    (r : ∀ q : ℕ, (ZMod q)ˣ) :
    (∑ q ∈ Icc 1 Q, ‖valueConvolutionDefect a b M N q (r q)‖) ≤
      nonprincipalMean a b M N Q := by
  unfold nonprincipalMean
  apply sum_le_sum
  intro q hq
  have hq0 : q ≠ 0 := by have h := (mem_Icc.mp hq).1; omega
  letI : NeZero q := ⟨hq0⟩
  exact norm_value_defect_le_nonprincipal a b M N q (r q)

/-- Literal AP errors for the actual value convolution, with arbitrary
 bounded complex long coefficients and uniform box exponents. -/
theorem uniform_prime_convolution_ap_bv {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1 / 2 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ c : ℝ, (39 / 100 : ℝ) ≤ c → c ≤ (61 / 100 : ℝ) →
      ∀ a : ℕ → ℂ, (∀ n, ‖a n‖ ≤ 1) →
      ∀ M : ℕ, (M : ℝ) ≤ 4 * Y ^ (1 - c) →
      ∀ r : ∀ q : ℕ, (ZMod q)ˣ,
      (∑ q ∈ Icc 1 ⌊Y ^ ((1 / 2 : ℝ) - eps)⌋₊,
        ‖valueConvolutionDefect a (setCoefficient (TwinH2.boxPrimes (Y ^ c)))
          M ⌊2 * Y ^ c⌋₊ q (r q)‖) ≤ K * Y / (Real.log Y) ^ A := by
  obtain ⟨K, hK, he⟩ := uniform_prime_convolution_bv hA heps heps1
  refine ⟨K, hK, ?_⟩
  filter_upwards [he] with Y hY
  intro c hc0 hc1 a ha M hM r
  exact (sum_value_defects_le_mean _ _ _ _ _ r).trans (hY c hc0 hc1 a ha M hM)

#print axioms uniform_prime_convolution_bv
#print axioms uniform_prime_convolution_ap_bv

end TwinH2.CharacterBilinear
