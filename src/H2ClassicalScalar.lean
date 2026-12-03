import H2ClassicalEnvelope
import BombieriVinogradov.Helpers.RealAnalysis.LogarithmicAbsorption

/-!
# Scalar logarithmic payments for ordinary value-convolution distribution

Every cutoff threshold here is chosen before the box exponent or either
coefficient sequence. The inequalities use a positive power gap below 1/2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical

namespace TwinH2.CharacterBilinear

theorem square_mul_rpow {L : ℝ} (hL : 0 < L) (B : ℝ) :
    L ^ 2 * L ^ B = L ^ (B + 2) := by
  rw [Real.rpow_add hL, Real.rpow_two]
  ring

theorem rpow_div_le_inv {L u v A : ℝ} (hL : 1 ≤ L) (huv : u + A ≤ v) :
    L ^ u / L ^ v ≤ 1 / L ^ A := by
  have hLpos : 0 < L := by linarith
  calc
    L ^ u / L ^ v = L ^ (u - v) := (Real.rpow_sub hLpos _ _).symm
    _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
    _ = 1 / L ^ A := by rw [Real.rpow_neg hLpos.le, one_div]

theorem power_log_payment {Y L A p delta : ℝ} (hY : 0 < Y) (hL : 0 < L)
    (hpay : L ^ (A + p) ≤ Y ^ delta) :
    Y ^ (1 - delta) * L ^ p ≤ Y / L ^ A := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL A)).mpr
  calc
    Y ^ (1 - delta) * L ^ p * L ^ A = Y ^ (1 - delta) * L ^ (A + p) := by
      rw [Real.rpow_add hL]
      ring
    _ ≤ Y ^ (1 - delta) * Y ^ delta :=
      mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = Y := by rw [← Real.rpow_add hY]; simp

/-- The real cutoff and its floor are uniformly comparable once log Y is large. -/
theorem log_floor_cutoff {L A : ℝ} (hL : 2 ≤ L) (hA : 0 ≤ A) :
    1 ≤ ⌊L ^ (A + 4)⌋₊ ∧
      (L ^ (A + 4)) / 2 ≤ (⌊L ^ (A + 4)⌋₊ : ℝ) ∧
      (⌊L ^ (A + 4)⌋₊ : ℝ) ≤ L ^ (A + 4) := by
  have hLone : 1 ≤ L := by linarith
  have hbase : 2 ≤ L ^ (A + 4) := by
    apply hL.trans
    simpa using (Real.rpow_le_rpow_of_exponent_le hLone (show (1 : ℝ) ≤ A + 4 by linarith))
  have hfloor := Nat.lt_floor_add_one (L ^ (A + 4))
  refine ⟨?_, ?_, Nat.floor_le (by positivity)⟩
  · apply Nat.le_floor
    norm_num
    linarith
  · linarith

/-- All four power-versus-log thresholds are fixed before any box parameter. -/
theorem eventually_classical_payments {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1 / 2 : ℝ)) :
    ∀ᶠ Y : ℝ in atTop,
      1 < Y ∧ 2 ≤ Real.log Y ∧
      (Real.log Y) ^ (A + 4) ≤ Y ^ ((1 / 2 : ℝ) - eps) ∧
      (Real.log Y) ^ (2 * A + 6) ≤ Y ^ (39 / 100 : ℝ) ∧
      (Real.log Y) ^ (A + 3) ≤ Y ^ (39 / 200 : ℝ) ∧
      (Real.log Y) ^ (A + 2) ≤ Y ^ eps := by
  have h1 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow
    (A + 4) (show (0 : ℝ) < 1 / 2 - eps by linarith)
  have h2 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow
    (2 * A + 6) (show (0 : ℝ) < 39 / 100 by norm_num)
  have h3 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow
    (A + 3) (show (0 : ℝ) < 39 / 200 by norm_num)
  have h4 := BombieriVinogradov.RealAnalysis.eventually_log_rpow_le_rpow (A + 2) heps
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop (Real.exp 2)] with
    Y hY1 hY2 hY3 hY4 hYexp
  have hexp : 1 < Real.exp (2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hY : 1 < Y := hexp.trans_le hYexp
  refine ⟨hY, ?_, hY1, hY2, hY3, hY4⟩
  have h := Real.log_le_log (Real.exp_pos (2 : ℝ)) hYexp
  simpa using h

#print axioms rpow_div_le_inv
#print axioms power_log_payment
#print axioms log_floor_cutoff
#print axioms eventually_classical_payments

end TwinH2.CharacterBilinear
