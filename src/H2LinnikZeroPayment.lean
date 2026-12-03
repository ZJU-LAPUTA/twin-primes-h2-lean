import H2LinnikZeroWeights
import H2QCommonPrimeEnergy
import H2DiagonalBudget

/-!
# Unconditional logarithmic payment of the actual common-q zero mode

The primitive-conductor mean is the proved common-modulus large-sieve/SW
endpoint.  The fixed mask perturbation is paid separately by a positive power
gap.  The constant and the threshold precede every angle, cutoff, coefficient,
carrier, and positive smooth scale.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem zero_constant_harmonic_bound (R S : ℕ) :
    (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ)) ≤
      216*(R:ℝ)*(1+log (S:ℝ))^3 := by
  have hc : (∑ q ∈ Icc 1 R, (216:ℝ)) = 216*(R:ℝ) := by simp [mul_comm]
  have hh : commonHarmonic S ≤ 1+log (S:ℝ) :=
    BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  calc
    _ = 216*(R:ℝ)*(1+log (S:ℝ))^2*commonHarmonic S := by
      rw [hc,← sum_mul]
      unfold commonHarmonic
      ring
    _ ≤ 216*(R:ℝ)*(1+log (S:ℝ))^2*(1+log (S:ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem zero_constant_log62 :
    ∀ᶠ Y : ℝ in atTop, ∀ (a : ℝ) (S R : ℕ),
      (9/100:ℝ) ≤ a → 1 ≤ S → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y^a →
      (1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ)) ≤
        Y^(2*a)/(log Y)^62 := by
  have he := power_gap_log_saving (ε := 9/100) (K := 1728)
    (by norm_num) (by norm_num) 64
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a S R ha hS hSY hRY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hL0 : 0 < log Y := by linarith
  have hS1 : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hLS0 : 0 ≤ 1+log (S:ℝ) := by linarith [Real.log_nonneg hS1]
  have hLS : 1+log (S:ℝ) ≤ 2*log Y := by
    have hh := Real.log_le_log (by linarith : (0:ℝ)<S) hSY
    linarith
  have hLS3 := pow_le_pow_left₀ hLS0 hLS 3
  have hYa : Y^a ≤ Y^(2*a-9/100) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hp := hpay (2*a-1)
  rw [show 1+(2*a-1)=2*a by ring] at hp
  calc
    _ ≤ 216*(R:ℝ)*(1+log (S:ℝ))^3 := zero_constant_harmonic_bound R S
    _ ≤ 216*Y^a*(1+log (S:ℝ))^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRY (by norm_num))
        (pow_nonneg hLS0 _)
    _ ≤ 216*Y^a*(2*log Y)^3 := mul_le_mul_of_nonneg_left hLS3 (by positivity)
    _ = 1728*Y^a*(log Y)^3 := by ring
    _ ≤ 1728*Y^(2*a-9/100)*(log Y)^3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYa (by norm_num))
        (pow_nonneg hL0.le _)
    _ = (1728*Y^(2*a-9/100)*log Y)*(log Y)^2 := by ring
    _ ≤ (Y^(2*a)/(log Y)^64)*(log Y)^2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = Y^(2*a)/(log Y)^62 := by
      rw [show (64:ℕ)=62+2 by norm_num,pow_add]
      field_simp [hL0.ne']

/-- The genuine complex-weighted zero mode is small. This does not estimate
the nonzero Poisson frequencies or the full high-modulus discrepancy. -/
theorem weightedCenteredZeroMode_box_log62 (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a θ M : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a → θ ≤ 73/128 → 0 < M →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y → (R:ℝ) ≤ Y^(a-δ) →
      ∀ (D : Finset ℕ), (∀ d ∈ D, (d:ℝ) ≤ Y^θ) →
      ∀ (g : ℕ → ℂ), (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) →
      ∀ (keep : ℕ → ℕ → ℕ → Prop),
      ‖weightedCenteredZeroMode (TwinH2.boxPrimes (Y^a)) D R S g keep M‖ ≤
        K*M*Y^(2*a)/(log Y)^62 := by
  obtain ⟨C,hC,hEnergy⟩ :=
    TwinH2.CommonModulusLS.common_boxPrime_character_energy_log62 δ hδ
  let K := |dyadicCutoffMass| *(4*C+1)+1
  have hK : 0 < K := by dsimp [K]; nlinarith [abs_nonneg dyadicCutoffMass]
  refine ⟨K,hK,?_⟩
  filter_upwards [hEnergy,zero_constant_log62,eventually_ge_atTop (2:ℝ)]
    with Y hEnergy hConstant hY
  intro a θ M S R ha hθ hM hS hR hSY hRY hRcut D hD g hg keep
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := Real.log_pos hY1
  let P := TwinH2.boxPrimes (Y^a)
  have hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p:ℝ) := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.2,(mem_filter.mp hp).2.1⟩
  have hE : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        primitiveDivisorCharacterEnergy P (q*h)) ≤ C*Y^(2*a)/(log Y)^62 := by
    simpa only [P,Nat.mul_comm] using hEnergy a S R ha hS hR hSY hRY hRcut
  have hRYa : (R:ℝ) ≤ Y^a := hRcut.trans
    (Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hConst := hConstant a S R ha hS hSY hRYa
  have hAvg : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        (4*primitiveDivisorCharacterEnergy P (q*h)+216)) ≤
        (4*C+1)*Y^(2*a)/(log Y)^62 := by
    have hsplit (h : ℕ) :
        (1/(h:ℝ))*(∑ q ∈ Icc 1 R, (4*primitiveDivisorCharacterEnergy P (q*h)+216)) =
        4*((1/(h:ℝ))*∑ q ∈ Icc 1 R, primitiveDivisorCharacterEnergy P (q*h)) +
        (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ) := by
      rw [sum_add_distrib,← mul_sum]
      ring
    calc
      _ = 4*((1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy P (q*h))) +
          (1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R, (216:ℝ)) := by
        simp_rw [hsplit]
        rw [sum_add_distrib,← mul_sum]
        ring
      _ ≤ 4*(C*Y^(2*a)/(log Y)^62)+Y^(2*a)/(log Y)^62 :=
        add_le_add (mul_le_mul_of_nonneg_left hE (by norm_num)) hConst
      _ = _ := by ring
  calc
    _ ≤ M*|dyadicCutoffMass| *(1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216)) :=
      weightedCenteredZeroMode_le hY1 ha hθ hM P D R S hP hD g hg keep
    _ = (M*|dyadicCutoffMass|)*((1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
          (4*primitiveDivisorCharacterEnergy P (q*h)+216))) := by ring
    _ ≤ (M*|dyadicCutoffMass|)*((4*C+1)*Y^(2*a)/(log Y)^62) :=
      mul_le_mul_of_nonneg_left hAvg (mul_nonneg hM.le (abs_nonneg _))
    _ = (|dyadicCutoffMass| *(4*C+1))*M*Y^(2*a)/(log Y)^62 := by ring
    _ ≤ K*M*Y^(2*a)/(log Y)^62 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hL0.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
      apply mul_le_mul_of_nonneg_right _ hM.le
      dsimp only [K]
      linarith

#print axioms zero_constant_harmonic_bound
#print axioms zero_constant_log62
#print axioms weightedCenteredZeroMode_box_log62
end TwinH2.Linnik
