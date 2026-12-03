import H2QErrorBudget
import TwinH2LinearAsymptoticCompat
import TwinH2IwaniecFiniteFamily

/-! Uniform finite-family error budget in the exact ordered-box convention. -/

open Real Filter Finset
open scoped Topology BigOperators

namespace TwinH2.Iwaniec

/-- Every row has a uniform log-six saving. The cutoff and threshold do not depend
on the box angles or on the particular well-factorable family. -/
theorem box_row_error_log_six {η θ C : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop,
      let D := ⌊Y^θ⌋₊
      let H := ⌊(log Y)^8⌋₊
      0 < H ∧ H ≤ D ∧ ∀ a b c : ℝ, a+b+c=1 →
        let M : ℝ := (boxTriples Y a b c).card
        squareSieveRowError D H Y M (C*Y/(log Y)^30) +
          M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η))
        ≤ (C+212+32*(1/log 2+1))*Y/(log Y)^6 := by
  have hc := coprime_loss_log_saving hη hθ.le hθ1 (by norm_num : (0:ℝ)<1) 6
  filter_upwards [hc, logarithmic_cutoff_le_level hθ,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with Y hcY hHD ht hY
  let D := ⌊Y^θ⌋₊
  let H := ⌊(log Y)^8⌋₊
  have hY0 : 0 < Y := by linarith
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hY hθ.le)
  have hDY : (D:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le θ)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hY hθ1)
  refine ⟨(logarithmic_cutoff_bounds ht).1,hHD,?_⟩
  intro a b c hsum
  let M : ℝ := (boxTriples Y a b c).card
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hMB : M ≤ 8*Y := boxTriples_card_le_eight hY0 hsum
  have hs := square_error_log_budget hY ht (by norm_num : (0:ℝ)≤8) hM hC hMB hD1 hDY
  have hs' : squareSieveRowError D H Y M (C*Y/(log Y)^30)
      ≤ (C+204+32*(1/log 2+1))*Y/(log Y)^6 := by
    simpa only [squareSieveRowError,show (4:ℝ)*8=32 by norm_num] using hs
  have ht0 : 0 < log Y := by linarith
  have hcp : M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η))
      ≤ 8*Y/(log Y)^6 := by
    calc
      _ ≤ M*(1/(log Y)^6) := mul_le_mul_of_nonneg_left hcY hM
      _ ≤ 8*Y*(1/(log Y)^6) := mul_le_mul_of_nonneg_right hMB (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (C+204+32*(1/log 2+1))*Y/(log Y)^6 + 8*Y/(log Y)^6 := add_le_add hs' hcp
    _ = _ := by ring

/-- A family with a fixed cardinal bound preserves the same uniform log-six saving. -/
theorem finite_family_error_log_six {η θ C L : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    ∀ᶠ Y : ℝ in atTop,
      let D := ⌊Y^θ⌋₊
      let H := ⌊(log Y)^8⌋₊
      0 < H ∧ H ≤ D ∧ ∀ a b c : ℝ, a+b+c=1 →
        ∀ {ι : Type} (tags : Finset ι), (tags.card:ℝ) ≤ L →
        let M : ℝ := (boxTriples Y a b c).card
        (tags.card:ℝ) * (squareSieveRowError D H Y M (C*Y/(log Y)^30) +
          M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η)))
        ≤ (L*(C+212+32*(1/log 2+1)))*Y/(log Y)^6 := by
  filter_upwards [box_row_error_log_six hη hθ hθ1 hC,
    eventually_ge_atTop (1:ℝ)] with Y hrow hY
  refine ⟨hrow.1,hrow.2.1,?_⟩
  intro a b c hsum ι tags htags
  have hlog : 0 ≤ log Y := Real.log_nonneg hY
  have hL2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  calc
    _ ≤ (tags.card:ℝ) * ((C+212+32*(1/log 2+1))*Y/(log Y)^6) :=
      mul_le_mul_of_nonneg_left (hrow.2.2 a b c hsum) (Nat.cast_nonneg _)
    _ ≤ L*((C+212+32*(1/log 2+1))*Y/(log Y)^6) :=
      mul_le_mul_of_nonneg_right htags (by positivity)
    _ = _ := by ring

/-- A fixed log-six error can be absorbed into any positive log-four allowance. -/
theorem log_six_error_absorb {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, R*Y/(log Y)^6 ≤ ε*Y/(log Y)^4 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (R/ε)),
    eventually_ge_atTop (1:ℝ)] with Y ht hY
  have ht1 : 1 ≤ log Y := (le_max_left _ _).trans ht
  have htR : R/ε ≤ log Y := (le_max_right _ _).trans ht
  have ht0 : 0 < log Y := zero_lt_one.trans_le ht1
  have hR' : R ≤ ε*(log Y)^2 := by
    have hh : R ≤ ε*log Y := by
      simpa only [mul_comm] using (div_le_iff₀ hε).mp htR
    have hsq : log Y ≤ (log Y)^2 := by nlinarith
    exact hh.trans (mul_le_mul_of_nonneg_left hsq hε.le)
  calc
    _ ≤ (ε*(log Y)^2)*Y/(log Y)^6 := by gcongr
    _ = _ := by field_simp [ht0.ne'] <;> ring

end TwinH2.Iwaniec
