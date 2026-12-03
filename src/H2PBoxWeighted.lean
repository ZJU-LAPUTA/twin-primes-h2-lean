import H2PBoxBV
import H2ConvolutionWeights
import H2TauTransfer
import TwinH2IwaniecPointwise

/-! Unconditional divisor-weighted distribution and arbitrary factorized
weight estimates in the classical range, for the original prime boxes. -/

open Filter Finset
open scoped BigOperators Classical
open TwinH2.Dispersion

namespace TwinH2.CharacterBilinear

/-- The complete divisor weight costs only a fixed logarithmic power.
There is no squarefree restriction on the modulus. -/
theorem primeBoxDiscrepancy_tau_bv {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1/2:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a b c : ℝ, h2BoxAngles a b c →
        (∑ d ∈ TwinH2.boxModuli (Y^((1/2:ℝ)-eps)),
          (d.divisors.card:ℝ)*‖TwinH2.primeBoxDiscrepancy Y a b c d‖) ≤
            K*Y/(Real.log Y)^A := by
  obtain ⟨U,hU,he⟩ := primeBoxDiscrepancy_bv
    (A := 2*A+8) (by positivity) heps heps1
  obtain ⟨K,hK,hTau⟩ := tau_weighted_log_saving A 62 U (by norm_num) hU.le
  refine ⟨K,hK,?_⟩
  filter_upwards [he,eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (2:ℝ)] with Y hmass hYexp hY2
  intro a b c hang
  have hY : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  let Q : ℕ := ⌊Y^((1/2:ℝ)-eps)⌋₊
  have hpow1 : (1:ℝ) ≤ Y^((1/2:ℝ)-eps) :=
    Real.one_le_rpow hY (show (0:ℝ) ≤ (1/2:ℝ)-eps by linarith)
  have hQ1 : 1 ≤ Q := Nat.le_floor (by simpa only [Nat.cast_one] using hpow1)
  have hQY : (Q:ℝ) ≤ Y := by
    calc
      _ ≤ Y^((1/2:ℝ)-eps) := Nat.floor_le (by positivity)
      _ ≤ Y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y := Real.rpow_one Y
  apply hTau Y Q (TwinH2.boxModuli (Y^((1/2:ℝ)-eps)))
    (fun d => ‖TwinH2.primeBoxDiscrepancy Y a b c d‖)
    hYexp hQ1 hQY (filter_subset _ _) (fun _ _ => norm_nonneg _)
  · intro d hd
    have hdI := mem_Icc.mp (mem_filter.mp hd).1
    have hdY : (d:ℝ) ≤ Y := (Nat.cast_le.mpr hdI.2).trans hQY
    have hφ : (0:ℝ) < d.totient := by
      exact_mod_cast Nat.totient_pos.mpr hdI.1
    have hp := TwinH2.Iwaniec.primeBoxDiscrepancy_le_62_mass hY
      hang.2.2.2.2 hdI.1 hdY
    have hh := (le_div_iff₀ hφ).mp hp
    simpa only [mul_comm] using hh
  · exact hmass a b c hang

/-- The original rectangular factorization weights are harmless below
Y^(1/2-eps), uniformly over the ranges and the chosen bounded factors. -/
theorem primeBox_fixed_split_low_bv {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1/2:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ R S : ℝ, ∀ f g : ArithmeticFunction ℂ,
        TwinH2.OrderOneAt R f → TwinH2.OrderOneAt S g →
        ‖∑ t ∈ (rectangle R S).filter
          (fun t => t.1*t.2 ∈ TwinH2.boxModuli (Y^((1/2:ℝ)-eps))),
          (f t.1*g t.2)*TwinH2.primeBoxDiscrepancy Y a b c (t.1*t.2)‖ ≤
            K*Y/(Real.log Y)^A := by
  obtain ⟨K,hK,he⟩ := primeBoxDiscrepancy_tau_bv hA heps heps1
  refine ⟨K,hK,?_⟩
  filter_upwards [he] with Y hY
  intro a b c hang R S f g hf hg
  exact (rectangle_error_norm_le_tau _ R S hf hg _).trans (hY a b c hang)

#print axioms primeBoxDiscrepancy_tau_bv
#print axioms primeBox_fixed_split_low_bv

end TwinH2.CharacterBilinear
