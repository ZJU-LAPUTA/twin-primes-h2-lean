import H2LinnikSmooth
import H2HighModuliAt

/-!
# Smooth weighted dispersion sufficient for the exact high-modulus target

The two bumps cover only the actual support of the long prime-pair
coefficient.  No assertion about the old full interval from 1 to 4M is
deduced from this smoother sufficient condition.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

theorem pairSmoothBlockEnergy_floor (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) :
    pairSmoothBlockEnergy P D R S g M =
      pairSmoothBlockEnergy P D (⌊R⌋₊:ℝ) (⌊S⌋₊:ℝ) g M := by
  simp only [pairSmoothBlockEnergy,smoothWeightedBlockEnergy,blockKernel,
    factorRange,Nat.floor_natCast]

theorem signed_error_le_of_smooth_blocks {Y a b c C : ℝ}
    (hY : 1 < Y) (hsum : a+b+c=1) (hC : 0 ≤ C)
    (Q R S : ℝ) (hR : 1 ≤ R) (hharm : 1+log R ≤ 4*(log Y)^2)
    (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g)
    (hblock : pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g
      (Y^(b+c)) ≤ C*Y^(1+a)/(log Y)^62) :
    ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖ ≤
      8*sqrt C*Y/(log Y)^30 := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < log Y := log_pos hY
  have hlogR : 0 ≤ log R := log_nonneg hR
  have hpower : Y^(1-a)*Y^(1+a) = Y^2 := by
    rw [← Real.rpow_add hY0,show (1-a)+(1+a)=(2:ℝ) by ring,Real.rpow_two]
  have hpay : (1+log R)/(log Y)^62 ≤ 4/(log Y)^60 := by
    apply (div_le_div_iff₀ (pow_pos hlog 62) (pow_pos hlog 60)).mpr
    rw [show (62:ℕ)=60+2 by norm_num,pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hharm (pow_nonneg hlog.le 60)]
  have hmajor : ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖^2 ≤
      (8*sqrt C*Y/(log Y)^30)^2 := by
    calc
      _ ≤ 16*(1+log R)*Y^(1-a)*
          pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) :=
        signed_error_sq_le_smooth_blocks hY0 hsum Q R S hR D hD hf hg
      _ ≤ 16*(1+log R)*Y^(1-a)*(C*Y^(1+a)/(log Y)^62) :=
        mul_le_mul_of_nonneg_left hblock (by positivity)
      _ = 16*C*(Y^(1-a)*Y^(1+a))*((1+log R)/(log Y)^62) := by ring
      _ = 16*C*Y^2*((1+log R)/(log Y)^62) := by rw [hpower]
      _ ≤ 16*C*Y^2*(4/(log Y)^60) := mul_le_mul_of_nonneg_left hpay (by positivity)
      _ = (8*sqrt C*Y/(log Y)^30)^2 := by
        simp only [div_pow,mul_pow,Real.sq_sqrt hC]
        ring
  exact le_of_sq_le_sq hmajor (by positivity)

/-- This is an unproved sufficient energy estimate, using both bumps M and
2M and the actual q weight.  It is not asserted equivalent to distribution. -/
def HighSmoothWeightedBlockEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ a b c : ℝ, h2BoxAngles a b c →
      let Q := Y^θ
      let R := Y^(ipSmallExponent a)
      let S := Y^(ipLargeExponentAt θ a)
      let D := (TwinH2.boxModuli Q).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
      ∀ g : ArithmeticFunction ℂ, OrderOneAt S g →
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) ≤
          C*Y^(1+a)/(log Y)^62

theorem highModulus_of_highSmoothWeightedBlock_at {θ : ℝ}
    (h : HighSmoothWeightedBlockEstimateAt θ) :
    HighModulusFixedSplitBoxEstimateAt θ := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨8*sqrt C,by positivity,?_⟩
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hblock hY
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hlog : 1 ≤ log Y := by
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
  have hlogR : log (Y^(ipSmallExponent a)) ≤ log Y := by
    rw [Real.log_rpow hY0]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right ha1 (show 0 ≤ log Y by linarith)
  have hharm : 1+log (Y^(ipSmallExponent a)) ≤ 4*(log Y)^2 := by nlinarith
  exact signed_error_le_of_smooth_blocks hY1 hsum hC _ _ _ hR hharm _
    (filter_subset _ _) hf hg (hblock a b c hang g hg)

theorem fixedSplit_of_highSmoothWeightedBlock_at {θ : ℝ} (hθ : 499/1000 ≤ θ)
    (h : HighSmoothWeightedBlockEstimateAt θ) : FixedSplitBoxEstimateAt θ :=
  fixedSplit_of_highModulus_at hθ (highModulus_of_highSmoothWeightedBlock_at h)

#print axioms pairSmoothBlockEnergy_floor
#print axioms signed_error_le_of_smooth_blocks
#print axioms highModulus_of_highSmoothWeightedBlock_at
#print axioms fixedSplit_of_highSmoothWeightedBlock_at
end TwinH2.Linnik
