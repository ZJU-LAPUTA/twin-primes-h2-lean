import H2ClassicalScalar

/-! # Paying the five classical distribution terms

This is a scalar inequality with all five terms retained. In particular the
Q sqrt(Y) term is paid using eps > 0; it is not discarded above the half level.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical

namespace TwinH2.CharacterBilinear

theorem classical_scalar_bound {Y c A C eps : ℝ} {M Q R : ℕ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (heps : 0 < eps)
    (hY : 1 < Y) (hL2 : 2 ≤ Real.log Y)
    (hc : (39 / 100 : ℝ) ≤ c)
    (hM : (M : ℝ) ≤ 4 * Y ^ (1 - c)) (hQpos : 1 ≤ Q) (hRpos : 1 ≤ R)
    (hQ : (Q : ℝ) ≤ Y ^ ((1 / 2 : ℝ) - eps))
    (hRlo : (Real.log Y) ^ (A + 4) / 2 ≤ (R : ℝ))
    (hRhi : (R : ℝ) ≤ (Real.log Y) ^ (A + 4))
    (hpay2 : (Real.log Y) ^ (2 * A + 6) ≤ Y ^ (39 / 100 : ℝ))
    (hpay3 : (Real.log Y) ^ (A + 3) ≤ Y ^ (39 / 200 : ℝ))
    (hpay4 : (Real.log Y) ^ (A + 2) ≤ Y ^ eps) :
    (1 + Real.log Q) ^ 2 *
      ((R : ℝ) * ((M : ℝ) * (C * Y ^ c / (Real.log Y) ^ (2 * A + 8) + 1)) +
        (648 * Y / (R : ℝ) + 432 * Y ^ (161 / 200 : ℝ) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y)) ≤
      (16 * C + 11248) * Y / (Real.log Y) ^ A := by
  let L : ℝ := Real.log Y
  let T : ℝ := Y / L ^ A
  have hY0 : 0 < Y := by linarith
  have hLone : 1 ≤ L := by dsimp [L]; linarith
  have hLpos : 0 < L := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRpos
  have hLB : 0 < L ^ (A + 4) := by positivity
  have hLD : 0 < L ^ (2 * A + 8) := by positivity
  have hlogQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQpos)
  have hQY : (Q : ℝ) ≤ Y := by
    apply hQ.trans
    simpa using (Real.rpow_le_rpow_of_exponent_le hY.le
      (show (1 / 2 : ℝ) - eps ≤ 1 by linarith))
  have hlogQ : Real.log (Q : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) hQY
  have houter : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    calc
      _ ≤ (2 * L) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hlog2 : 2 + Real.log (Q : ℝ) ≤ 3 * L := by linarith
  have hmprod : (M : ℝ) * Y ^ c ≤ 4 * Y := by
    calc
      _ ≤ (4 * Y ^ (1 - c)) * Y ^ c := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 4 * Y := by rw [mul_assoc, ← Real.rpow_add hY0]; simp
  have hm61 : (M : ℝ) ≤ 4 * Y ^ (61 / 100 : ℝ) := by
    apply hM.trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)) (by norm_num)
  have hp2 : Y ^ (61 / 100 : ℝ) * L ^ (A + 6) ≤ T := by
    have h := power_log_payment (A := A) (p := A + 6) (delta := 39 / 100)
      hY0 hLpos (by convert hpay2 using 1 <;> dsimp [L] <;> congr 1 <;> ring)
    simpa only [show (1 : ℝ) - 39 / 100 = 61 / 100 by norm_num] using h
  have hp3 : Y ^ (161 / 200 : ℝ) * L ^ 3 ≤ T := by
    have h := power_log_payment (A := A) (p := 3) (delta := 39 / 200)
      hY0 hLpos hpay3
    simpa only [show (1 : ℝ) - 39 / 200 = 161 / 200 by norm_num, Real.rpow_ofNat] using h
  have hp4 : Y ^ (1 - eps) * L ^ 2 ≤ T := by
    have h := power_log_payment (A := A) (p := 2) (delta := eps) hY0 hLpos hpay4
    simpa only [Real.rpow_two] using h
  have hsmall1 : L ^ 2 * (R : ℝ) * ((M : ℝ) * C * Y ^ c / L ^ (2 * A + 8)) ≤
      4 * C * T := by
    calc
      _ = (C / L ^ (2 * A + 8)) * (L ^ 2 * (R : ℝ)) * ((M : ℝ) * Y ^ c) := by ring
      _ ≤ (C / L ^ (2 * A + 8)) * (L ^ 2 * L ^ (A + 4)) * (4 * Y) := by gcongr
      _ = 4 * C * Y * (L ^ (A + 6) / L ^ (2 * A + 8)) := by
        rw [square_mul_rpow hLpos]
        rw [show A + 4 + 2 = A + 6 by ring]
        ring
      _ ≤ 4 * C * Y * (1 / L ^ A) :=
        mul_le_mul_of_nonneg_left (rpow_div_le_inv hLone (by linarith)) (by positivity)
      _ = 4 * C * T := by dsimp [T]; ring
  have hsmall2 : L ^ 2 * (R : ℝ) * (M : ℝ) ≤ 4 * T := by
    calc
      _ ≤ (L ^ 2 * L ^ (A + 4)) * (4 * Y ^ (61 / 100 : ℝ)) := by gcongr
      _ = 4 * (Y ^ (61 / 100 : ℝ) * L ^ (A + 6)) := by
        rw [square_mul_rpow hLpos]
        rw [show A + 4 + 2 = A + 6 by ring]
        ring
      _ ≤ 4 * T := mul_le_mul_of_nonneg_left hp2 (by norm_num)
  have hinv : 1 / (R : ℝ) ≤ 2 / L ^ (A + 4) := by
    apply (div_le_div_iff₀ hR0 hLB).mpr
    dsimp [L] at *
    linarith
  have htail1 : L ^ 2 * (648 * Y / (R : ℝ)) ≤ 1296 * T := by
    calc
      _ = (648 * Y * L ^ 2) * (1 / (R : ℝ)) := by ring
      _ ≤ (648 * Y * L ^ 2) * (2 / L ^ (A + 4)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 1296 * Y * (L ^ (2 : ℝ) / L ^ (A + 4)) := by rw [Real.rpow_two]; ring
      _ ≤ 1296 * Y * (1 / L ^ A) :=
        mul_le_mul_of_nonneg_left (rpow_div_le_inv hLone (by linarith)) (by positivity)
      _ = 1296 * T := by dsimp [T]; ring
  have htail2 : L ^ 2 * (432 * Y ^ (161 / 200 : ℝ) * (2 + Real.log Q)) ≤ 1296 * T := by
    calc
      _ ≤ L ^ 2 * (432 * Y ^ (161 / 200 : ℝ) * (3 * L)) := by gcongr
      _ = 1296 * (Y ^ (161 / 200 : ℝ) * L ^ 3) := by ring
      _ ≤ 1296 * T := mul_le_mul_of_nonneg_left hp3 (by norm_num)
  have hQsqrt : (Q : ℝ) * Real.sqrt Y ≤ Y ^ (1 - eps) := by
    calc
      _ ≤ Y ^ ((1 / 2 : ℝ) - eps) * Real.sqrt Y :=
        mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = Y ^ (1 - eps) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
        congr 1
        ring
  have htail3 : L ^ 2 * (216 * Q * Real.sqrt Y) ≤ 216 * T := by
    calc
      _ = 216 * L ^ 2 * ((Q : ℝ) * Real.sqrt Y) := by ring
      _ ≤ 216 * L ^ 2 * Y ^ (1 - eps) :=
        mul_le_mul_of_nonneg_left hQsqrt (by positivity)
      _ = 216 * (Y ^ (1 - eps) * L ^ 2) := by ring
      _ ≤ 216 * T := mul_le_mul_of_nonneg_left hp4 (by norm_num)
  calc
    _ ≤ (4 * L ^ 2) *
      ((R : ℝ) * ((M : ℝ) * (C * Y ^ c / L ^ (2 * A + 8) + 1)) +
        (648 * Y / (R : ℝ) + 432 * Y ^ (161 / 200 : ℝ) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y)) := by
      exact mul_le_mul_of_nonneg_right houter (by positivity)
    _ = 4 * (L ^ 2 * (R : ℝ) * ((M : ℝ) * C * Y ^ c / L ^ (2 * A + 8)) +
        L ^ 2 * (R : ℝ) * (M : ℝ) + L ^ 2 * (648 * Y / (R : ℝ)) +
        L ^ 2 * (432 * Y ^ (161 / 200 : ℝ) * (2 + Real.log Q)) +
        L ^ 2 * (216 * Q * Real.sqrt Y)) := by ring
    _ ≤ 4 * (4 * C * T + 4 * T + 1296 * T + 1296 * T + 216 * T) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add (add_le_add hsmall1 hsmall2) htail1) htail2) htail3)
        (by norm_num)
    _ = (16 * C + 11248) * T := by ring
    _ = _ := by dsimp [T, L]; ring

#print axioms classical_scalar_bound

end TwinH2.CharacterBilinear
