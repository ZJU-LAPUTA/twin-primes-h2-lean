import TwinH2Shells
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary uniform budget for the squarefree transfer at logarithmic cutoff eight. -/
open Real Filter Finset
open scoped Topology BigOperators

namespace TwinH2

theorem boxPrimes_card_le_twice {u : ℝ} (hu : 0 ≤ u) :
    ((boxPrimes u).card : ℝ) ≤ 2*u := by
  calc
    _ ≤ ((Finset.Icc 1 ⌊2*u⌋₊).card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 ⌊2*u⌋₊) _)
    _ = (⌊2*u⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by positivity)

theorem boxTriples_card_le_eight {Y a b c : ℝ} (hY : 0 < Y) (hs : a+b+c=1) :
    ((boxTriples Y a b c).card : ℝ) ≤ 8*Y := by
  have hcard₁ := Finset.card_product (boxPrimes (Y^a)) ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
  have hcard₂ := Finset.card_product (boxPrimes (Y^b)) (boxPrimes (Y^c))
  change (boxTriples Y a b c).card = _ at hcard₁
  change ((boxPrimes (Y^b)).product (boxPrimes (Y^c))).card = _ at hcard₂
  rw [hcard₂] at hcard₁
  rw [hcard₁, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (2*Y^a)*((2*Y^b)*(2*Y^c)) := by
      gcongr
      · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
      · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
      · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
    _ = 8*Y := by
      calc
        _ = 8*(Y^a*Y^b*Y^c) := by ring
        _ = _ := by rw [← Real.rpow_add hY,← Real.rpow_add hY,hs,Real.rpow_one]

theorem logarithmic_cutoff_bounds {t : ℝ} (ht : 2 ≤ t) :
    0 < ⌊t^8⌋₊ ∧ (⌊t^8⌋₊ : ℝ) ≤ t^8 ∧ t^8/2 ≤ (⌊t^8⌋₊ : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hpow : (2:ℝ) ≤ t^8 := by
    calc (2:ℝ) ≤ 2^8 := by norm_num
         _ ≤ t^8 := pow_le_pow_left₀ (by norm_num) ht _
  have hlo := Nat.lt_floor_add_one (t^8)
  have hh : t^8/2 ≤ (⌊t^8⌋₊ : ℝ) := by linarith
  refine ⟨?_,Nat.floor_le (pow_nonneg ht0.le _),hh⟩
  have hp : (0:ℝ) < (⌊t^8⌋₊ : ℝ) := (by positivity : 0 < t^8/2).trans_le hh
  exact_mod_cast hp

theorem logarithmic_cutoff_le_level {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ Y : ℝ in atTop, ⌊(log Y)^8⌋₊ ≤ ⌊Y^θ⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ) hθ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with Y hh hY
  apply Nat.floor_mono
  have hh' : |(log Y)^8| ≤ Y^θ := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Y) θ),one_mul] using hh
  exact (le_abs_self _).trans hh'

/-- The original log^(-30) mean estimate loses at most log^24 in the small-square piece.
The large-square piece uses the same cutoff H=floor(log(Y)^8). -/
theorem square_error_log_budget {Y B M C : ℝ} {D : ℕ}
    (hY : 1 ≤ Y) (ht : 2 ≤ log Y) (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hMB : M ≤ B*Y) (hD1 : 1 ≤ D) (hDY : (D:ℝ) ≤ Y) :
    let H := ⌊(log Y)^8⌋₊
    (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) *
        (C*Y/(log Y)^30) +
      ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
      ≤ (C+204+4*B*(1/log 2+1))*Y/(log Y)^6 := by
  let t := log Y
  let k : ℝ := 1/log 2+1
  let H := ⌊t^8⌋₊
  have ht2 : 2 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hY0 : 0 < Y := by linarith
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨hH,hHup,hHlo⟩ := logarithmic_cutoff_bounds ht2
  change 0 < H at hH
  change (H:ℝ) ≤ t^8 at hHup
  change t^8/2 ≤ (H:ℝ) at hHlo
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
  have hlogD : log (D:ℝ) ≤ t := Real.log_le_log hD0 hDY
  have hlogD0 : 0 ≤ log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
  have hnatlog : (Nat.log 2 D:ℝ)+1 ≤ k*t := by
    have hn := Real.natLog_le_logb D 2
    rw [Real.logb] at hn
    have hd := div_le_div_of_nonneg_right hlogD hL.le
    calc
      _ ≤ t/log 2+1 := by linarith [hn.trans hd]
      _ ≤ t/log 2+t := by linarith
      _ = _ := by dsimp [k]; ring
  have hlogplus : 1+log (D:ℝ) ≤ 2*t := by linarith
  have hsum : (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0))
      ≤ t^24 := by
    calc
      _ ≤ (H:ℝ)^3 := squarefree_loss_bound H
      _ ≤ (t^8)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHup _
      _ = _ := by ring
  have hsmall :
      (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) *
        (C*Y/t^30) ≤ C*Y/t^6 := by
    calc
      _ ≤ t^24*(C*Y/t^30) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by field_simp [ht0.ne'] <;> ring
  have hnum :
      (48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ)
      ≤ (102+2*B*k)*Y*t^2 := by
    calc
      _ ≤ (48*Y+B*Y*(k*t))*(2*t)+6*Y := by gcongr
      _ = 96*Y*t + 2*B*k*Y*t^2 + 6*Y := by ring
      _ ≤ 96*Y*t^2 + 2*B*k*Y*t^2 + 6*Y*t^2 := by
        have h1 : t ≤ t^2 := by nlinarith
        have h2 : (1:ℝ) ≤ t^2 := by nlinarith
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 96*Y)) le_rfl)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6*Y))
      _ = _ := by ring
  have htail :
      ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
      ≤ (204+4*B*k)*Y/t^6 := by
    calc
      _ ≤ ((102+2*B*k)*Y*t^2)/(H:ℝ) := div_le_div_of_nonneg_right hnum hH0.le
      _ ≤ ((102+2*B*k)*Y*t^2)/(t^8/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo
      _ = _ := by field_simp [ht0.ne'] <;> ring
  change _ ≤ (C+204+4*B*k)*Y/t^6
  calc
    _ ≤ C*Y/t^6 + (204+4*B*k)*Y/t^6 := add_le_add hsmall htail
    _ = _ := by ring

end TwinH2
