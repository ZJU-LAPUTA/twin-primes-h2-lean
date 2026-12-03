import H2SplitMassRotatedConductors
import H2SplitMassRotatedZero

/-! The actual masked common-modulus zero term and principal residual
uniformly save seventy logarithms before summing the dyadic cells. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical Topology
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

theorem zero_constant_log70 :
    ∀ᶠ Y : ℝ in atTop, ∀ (a : ℝ) (S R : ℕ),
      (9/100:ℝ) ≤ a → 1 ≤ S → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y^a →
      (1+log (S:ℝ))^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ _q ∈ Icc 1 R, (216:ℝ)) ≤
        Y^(2*a)/(log Y)^70 := by
  have he := power_gap_log_saving (ε := 9/100) (K := 1728)
    (by norm_num) (by norm_num) 72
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
    _ ≤ (Y^(2*a)/(log Y)^72)*(log Y)^2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = Y^(2*a)/(log Y)^70 := by
      rw [show (72:ℕ)=70+2 by norm_num,pow_add]
      field_simp [hL0.ne']

/-- The genuine complex-weighted zero mode is small. This does not estimate
the nonzero Poisson frequencies or the full high-modulus discrepancy. -/
theorem weightedCenteredZeroMode_box_log70 (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a θ M : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a → θ ≤ 73/128 → 0 < M →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y → (R:ℝ) ≤ Y^(a-δ) →
      ∀ (D : Finset ℕ), (∀ d ∈ D, (d:ℝ) ≤ Y^θ) →
      ∀ (g : ℕ → ℂ), (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) →
      ∀ (keep : ℕ → ℕ → ℕ → Prop),
      ‖weightedCenteredZeroMode (TwinH2.boxPrimes (Y^a)) D R S g keep M‖ ≤
        K*M*Y^(2*a)/(log Y)^70 := by
  obtain ⟨C,hC,hEnergy⟩ :=
    TwinH2.CommonModulusLS.common_boxPrime_character_energy_log70 δ hδ
  let K := |dyadicCutoffMass| *(4*C+1)+1
  have hK : 0 < K := by dsimp [K]; nlinarith [abs_nonneg dyadicCutoffMass]
  refine ⟨K,hK,?_⟩
  filter_upwards [hEnergy,zero_constant_log70,eventually_ge_atTop (2:ℝ)]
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
        primitiveDivisorCharacterEnergy P (q*h)) ≤ C*Y^(2*a)/(log Y)^70 := by
    simpa only [P,Nat.mul_comm] using hEnergy a S R ha hS hR hSY hRY hRcut
  have hRYa : (R:ℝ) ≤ Y^a := hRcut.trans
    (Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hConst := hConstant a S R ha hS hSY hRYa
  have hAvg : (1+log (S:ℝ))^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
        (4*primitiveDivisorCharacterEnergy P (q*h)+216)) ≤
        (4*C+1)*Y^(2*a)/(log Y)^70 := by
    have hsplit (h : ℕ) :
        (1/(h:ℝ))*(∑ q ∈ Icc 1 R, (4*primitiveDivisorCharacterEnergy P (q*h)+216)) =
        4*((1/(h:ℝ))*∑ q ∈ Icc 1 R, primitiveDivisorCharacterEnergy P (q*h)) +
        (1/(h:ℝ))*∑ _q ∈ Icc 1 R, (216:ℝ) := by
      rw [sum_add_distrib,← mul_sum]
      ring
    calc
      _ = 4*((1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy P (q*h))) +
          (1+log (S:ℝ))^2 *
          (∑ h ∈ Icc 1 S, (1/(h:ℝ))*∑ _q ∈ Icc 1 R, (216:ℝ)) := by
        simp_rw [hsplit]
        rw [sum_add_distrib,← mul_sum]
        ring
      _ ≤ 4*(C*Y^(2*a)/(log Y)^70)+Y^(2*a)/(log Y)^70 :=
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
    _ ≤ (M*|dyadicCutoffMass|)*((4*C+1)*Y^(2*a)/(log Y)^70) :=
      mul_le_mul_of_nonneg_left hAvg (mul_nonneg hM.le (abs_nonneg _))
    _ = (|dyadicCutoffMass| *(4*C+1))*M*Y^(2*a)/(log Y)^70 := by ring
    _ ≤ K*M*Y^(2*a)/(log Y)^70 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hL0.le _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY0.le _)
      apply mul_le_mul_of_nonneg_right _ hM.le
      dsimp only [K]
      linarith

theorem principal_rotated_expression_log70 {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000  →  0 ≤ r  →  0 ≤ s  →  r+s ≤ 541/1000  → 
      C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤ 
        Y^(1+a)/(log Y)^70 := by
  have he := power_gap_polynomial_log_saving (ε:=4/1000) (K:=67109888*C)
    (by norm_num) (by positivity) 24 70
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a r s ha hr hs hrs
  exact (principal_rotated_expression_le_power hY ha hr hs hrs hC).trans (hpay a)

theorem principal_rotated_sum_log70 :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000 → 0 ≤ r → 0 ≤ s → r+s ≤ 541/1000 →
      ∀ M : ℝ, 0 < M → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum (TwinH2.boxPrimes (Y^a)) D
          ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep (principalPairRemainder M)‖ ≤
        Y^(1+a)/(log Y)^70 := by
  obtain ⟨C,hC,hbound⟩ := principal_pair_sum_arithmetic_bound
  have he := principal_rotated_expression_log70 hC.le
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with Y hpay hY
  intro a r s ha hr hs hrs M hM D hD g hg keep
  have hR : 1 ≤ Y^r := Real.one_le_rpow hY hr
  have hS : 1 ≤ Y^s := Real.one_le_rpow hY hs
  have hLr : 0 ≤ 1+log (Y^r) := by have := log_nonneg hR; linarith
  have hLs : 0 ≤ 1+log (Y^s) := by have := log_nonneg hS; linarith
  have hcard := TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg (by linarith : 0 ≤ Y) a)
  have he0 : 0 ≤ 2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
      (1+log (Y^r))^16*(1+log (Y^s))^8 := by positivity
  calc
    _ ≤ C*((TwinH2.boxPrimes (Y^a)).card:ℝ)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      hbound M hM _ D _ _ hR hS hD g hg keep
    _ ≤ C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC.le) he0
    _ ≤ _ := hpay a r s ha hr hs hrs


/-- Both corrections for every modulus subset, pair restriction and bounded
complex inner coefficient. The smoothing scale may be any positive real. -/
theorem rotated_zero_and_principal_log70 :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → 0 ≤ r → r ≤ u-1/1000 →
      0 ≤ s → s ≤ 542/1000-u → ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)),
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop, ∀ M : ℝ, 0 < M →
        ‖weightedCenteredZeroMode (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep M‖ ≤
          K*M*Y^(2*u)/(log Y)^70 ∧
        ‖commonWeightedPairSum (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep
          (principalPairRemainder M)‖ ≤ Y^(1+u)/(log Y)^70 := by
  obtain ⟨K,hK,hzero⟩ := weightedCenteredZeroMode_box_log70 (1/1000 : ℝ) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hzero,principal_rotated_sum_log70,eventually_ge_atTop (1 : ℝ)] with Y hz hp hY
  intro u r s hu hU hr hru hs hsu D hD g hg keep M hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hf (e : ℝ) (he : e ≤ 1) : (⌊Y^e⌋₊ : ℝ) ≤ Y := by
    apply (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY he
  have hfloor (e : ℝ) (he : 0 ≤ e) : 1 ≤ ⌊Y^e⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hY he)
  have hcut : (⌊Y^r⌋₊ : ℝ) ≤ Y^(u-1/1000) :=
    (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans (Real.rpow_le_rpow_of_exponent_le hY hru)
  have hmod {d : ℕ} (hd : d ∈ D) : 0 < d ∧ d.Coprime 2 ∧ (d : ℝ) ≤ Y^(541/1000 : ℝ) := by
    obtain ⟨hi,hodd⟩ := mem_filter.mp (hD hd)
    exact ⟨(mem_Icc.mp hi).1,hodd,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (Nat.floor_le (Real.rpow_nonneg hY₀.le _))⟩
  exact ⟨hz u (541/1000) M ⌊Y^s⌋₊ ⌊Y^r⌋₊ (by linarith) (by norm_num) hM
    (hfloor s hs) (hfloor r hr) (hf s (by linarith)) (hf r (by linarith)) hcut
    D (fun _ hd => (hmod hd).2.2) g hg keep,
    hp u r s hU hr hs (by linarith) M hM D (fun _ hd => ⟨(hmod hd).1,(hmod hd).2.1⟩)
      g hg keep⟩


#print axioms weightedCenteredZeroMode_box_log70
#print axioms principal_rotated_sum_log70
#print axioms rotated_zero_and_principal_log70
end TwinH2.Linnik
