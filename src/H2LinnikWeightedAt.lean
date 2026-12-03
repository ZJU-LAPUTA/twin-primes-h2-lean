import H2LinnikWeighted
import H2HighModuliAt

/-! Harmonic common-q preparation at an arbitrary fixed level theta.
The energy estimate is explicitly unproved; its implication is only sufficient.
C and the Y threshold may depend on theta, but precede all angles and weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik

/-- A second sufficient target, with harmonic q weighting. It is unproved.
Constants and the threshold precede all angles and complex g. -/
def HighWeightedBlockDispersionEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ a b c : ℝ, h2BoxAngles a b c →
      let Q := Y^θ
      let R := Y^(ipSmallExponent a)
      let S := Y^(ipLargeExponentAt θ a)
      let D := (TwinH2.boxModuli Q).filter (fun d => ⌊Y^(499/1000 : ℝ)⌋₊ < d)
      ∀ g : ArithmeticFunction ℂ, OrderOneAt S g →
        weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g ⌊4*Y^(b+c)⌋₊ ≤
          C*Y^(1+a)/(Real.log Y)^62

theorem highModulus_of_highWeightedBlock_at {θ : ℝ}
    (h : HighWeightedBlockDispersionEstimateAt θ) :
    HighModulusFixedSplitBoxEstimateAt θ := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨8*Real.sqrt C, by positivity, ?_⟩
  filter_upwards [he, eventually_ge_atTop (Real.exp 1)] with Y hblock hY
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hlog : 1 ≤ Real.log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  intro a b c hang
  dsimp only
  intro f g hf hg
  have hsum : a+b+c=1 := hang.2.2.2.2
  have ha0 : 0 ≤ ipSmallExponent a := by
    unfold ipSmallExponent
    linarith [hang.1]
  have ha1 : ipSmallExponent a ≤ 1 := by
    unfold ipSmallExponent
    linarith [hang.2.1]
  have hR : 1 ≤ Y^(ipSmallExponent a) := Real.one_le_rpow hY1.le ha0
  have hlogR : Real.log (Y^(ipSmallExponent a)) ≤ Real.log Y := by
    rw [Real.log_rpow hY0]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ha1 (show 0 ≤ Real.log Y by linarith)
  have hharm : 1+Real.log (Y^(ipSmallExponent a)) ≤ 4*(Real.log Y)^2 := by
    nlinarith
  exact signed_error_le_of_weighted_blocks hY1 hsum hC _ _ _ hR hharm _
    (filter_subset _ _) hf hg (hblock a b c hang g hg)

theorem fixedSplit_of_highWeightedBlock_at {θ : ℝ} (hθ : 499/1000 ≤ θ)
    (h : HighWeightedBlockDispersionEstimateAt θ) : FixedSplitBoxEstimateAt θ :=
  fixedSplit_of_highModulus_at hθ (highModulus_of_highWeightedBlock_at h)


#print axioms highModulus_of_highWeightedBlock_at
#print axioms fixedSplit_of_highWeightedBlock_at
end TwinH2.Linnik
