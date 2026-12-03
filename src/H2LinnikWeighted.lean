import H2LinnikBlocks
import H2HighModuli
import BombieriVinogradov.Helpers.RealAnalysis.HarmonicIcc

/-!
# Common-q dispersion with harmonic Cauchy weights

The small factor q is retained, and the Cauchy weight is 1/q. This avoids
charging every small-q block the largest allowed R. All original carriers,
complex coefficients, and coprimality principal subtractions are unchanged.
The high weighted energy bound introduced at the end remains unproved;
only its sufficient implication to the exact original target is proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik

def weightedBlockDispersionEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ q ∈ factorRange R, (q:ℝ) *
    ∑ m ∈ Icc 1 M, ‖blockKernel P D S g q m‖^2

theorem weightedBlockDispersionEnergy_nonneg (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℕ) : 0 ≤ weightedBlockDispersionEnergy P D R S g M := by
  exact sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Weighted complex Cauchy--Schwarz; no absolute value enters the kernel. -/
theorem norm_sum_mul_sq_le_harmonic (T : Finset ℕ)
    (hT : ∀ q ∈ T, 0 < q) (u v : ℕ → ℂ) :
    ‖∑ q ∈ T, u q*v q‖^2 ≤
      (∑ q ∈ T, ‖u q‖^2/(q:ℝ)) * ∑ q ∈ T, (q:ℝ)*‖v q‖^2 := by
  let z : ℕ → ℂ := fun q => (Real.sqrt (q:ℝ) : ℂ)
  have hz (q : ℕ) : ‖z q‖^2 = (q:ℝ) := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg q)]
  have hzne (q : ℕ) (hq : q ∈ T) : z q ≠ 0 := by
    have hp : 0 < (q:ℝ) := by exact_mod_cast hT q hq
    change (Real.sqrt (q:ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hid : (∑ q ∈ T, (u q/z q)*(z q*v q)) = ∑ q ∈ T, u q*v q := by
    apply sum_congr rfl
    intro q hq
    rw [← mul_assoc, div_mul_cancel₀ _ (hzne q hq)]
  have hleft : (∑ q ∈ T, ‖u q/z q‖^2) = ∑ q ∈ T, ‖u q‖^2/(q:ℝ) := by
    apply sum_congr rfl
    intro q _
    rw [norm_div, div_pow, hz]
  have hright : (∑ q ∈ T, ‖z q*v q‖^2) = ∑ q ∈ T, (q:ℝ)*‖v q‖^2 := by
    apply sum_congr rfl
    intro q _
    rw [norm_mul, mul_pow, hz]
  have h := norm_sum_mul_sq_le T (fun q => u q/z q) (fun q => z q*v q)
  rwa [hid, hleft, hright] at h

theorem factorRange_harmonic_energy_le {R : ℝ} (hR : 1 ≤ R)
    {f : ArithmeticFunction ℂ} (hf : OrderOneAt R f) :
    (∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) ≤ 1+Real.log R := by
  have hfloor : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hfloorpos : (0:ℝ) < ⌊R⌋₊ := by exact_mod_cast (by omega : 0 < ⌊R⌋₊)
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊R⌋₊, 1/(q:ℝ) := by
      apply sum_le_sum
      intro q hq
      have h := hf.2 q
      have hn := norm_nonneg (f q)
      exact div_le_div_of_nonneg_right (by nlinarith : ‖f q‖^2 ≤ 1) (Nat.cast_nonneg _)
    _ ≤ 1+Real.log (⌊R⌋₊ : ℝ) :=
      BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log _
    _ ≤ 1+Real.log R := by
      linarith [Real.log_le_log hfloorpos (Nat.floor_le (show 0 ≤ R by linarith))]

theorem signed_error_sq_le_weighted_factors {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (Q R S : ℝ) (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖^2 ≤
      (∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) *
      (∑ m ∈ Icc 1 M, ‖primePairCoefficient (Y^b) (Y^c) m‖^2) *
      weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g M := by
  rw [signed_error_eq_blocks hY a b c M hM Q R S D hD hf hg]
  apply (norm_sum_mul_sq_le_harmonic _ (by
    intro q hq
    exact (mem_Icc.mp hq).1) _ _).trans
  have hb :
      (∑ q ∈ factorRange R, (q:ℝ)*
        ‖∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
          blockKernel (TwinH2.boxPrimes (Y^a)) D S g q m‖^2) ≤
      (∑ m ∈ Icc 1 M, ‖primePairCoefficient (Y^b) (Y^c) m‖^2) *
        weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g M := by
    unfold weightedBlockDispersionEnergy
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have h := mul_le_mul_of_nonneg_left
      (norm_sum_mul_sq_le (Icc 1 M) (primePairCoefficient (Y^b) (Y^c))
        (blockKernel (TwinH2.boxPrimes (Y^a)) D S g q)) (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    exact h.trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hb
    (sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))).trans_eq
      (mul_assoc _ _ _).symm

theorem signed_error_sq_le_weighted_blocks {Y a b c : ℝ} (hY : 0 < Y)
    (hsum : a+b+c=1) (Q R S : ℝ) (hR : 1 ≤ R)
    (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖^2 ≤
      16*(1+Real.log R)*Y^(1-a)*
        weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g ⌊4*Y^(b+c)⌋₊ := by
  apply (signed_error_sq_le_weighted_factors hY a b c _ le_rfl Q R S D hD hf hg).trans
  have hh := factorRange_harmonic_energy_le hR hf
  have hb := long_prime_pair_energy hY hsum
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  apply mul_le_mul_of_nonneg_right _ (weightedBlockDispersionEnergy_nonneg _ _ _ _ _ _)
  exact (mul_le_mul hh hb (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq
    (by ring)

/-- The log^62 bound is a hypothesis, not a proved energy estimate. -/
theorem signed_error_le_of_weighted_blocks {Y a b c C : ℝ}
    (hY : 1 < Y) (hsum : a+b+c=1) (hC : 0 ≤ C)
    (Q R S : ℝ) (hR : 1 ≤ R) (hharm : 1+Real.log R ≤ 4*(Real.log Y)^2)
    (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g)
    (hblock : weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g
      ⌊4*Y^(b+c)⌋₊ ≤ C*Y^(1+a)/(Real.log Y)^62) :
    ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖ ≤
      8*Real.sqrt C*Y/(Real.log Y)^30 := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos hY
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hpower : Y^(1-a)*Y^(1+a) = Y^2 := by
    rw [← Real.rpow_add hY0, show (1-a)+(1+a)=(2:ℝ) by ring, Real.rpow_two]
  have hpay : (1+Real.log R)/(Real.log Y)^62 ≤ 4/(Real.log Y)^60 := by
    apply (div_le_div_iff₀ (pow_pos hlog 62) (pow_pos hlog 60)).mpr
    rw [show (62:ℕ)=60+2 by norm_num, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hharm (pow_nonneg hlog.le 60)]
  have hmajor : ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖^2 ≤
      (8*Real.sqrt C*Y/(Real.log Y)^30)^2 := by
    calc
      _ ≤ 16*(1+Real.log R)*Y^(1-a)*
          weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g ⌊4*Y^(b+c)⌋₊ :=
        signed_error_sq_le_weighted_blocks hY0 hsum Q R S hR D hD hf hg
      _ ≤ 16*(1+Real.log R)*Y^(1-a)*(C*Y^(1+a)/(Real.log Y)^62) :=
        mul_le_mul_of_nonneg_left hblock (by positivity)
      _ = 16*C*(Y^(1-a)*Y^(1+a))*((1+Real.log R)/(Real.log Y)^62) := by ring
      _ = 16*C*Y^2*((1+Real.log R)/(Real.log Y)^62) := by rw [hpower]
      _ ≤ 16*C*Y^2*(4/(Real.log Y)^60) := mul_le_mul_of_nonneg_left hpay (by positivity)
      _ = (8*Real.sqrt C*Y/(Real.log Y)^30)^2 := by
        simp only [div_pow, mul_pow, Real.sq_sqrt hC]
        ring
  exact le_of_sq_le_sq hmajor (by positivity)

/-- A second sufficient target, with harmonic q weighting. It is unproved.
Constants and the threshold precede all angles and complex g. -/
def HighWeightedBlockDispersionEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ a b c : ℝ, h2BoxAngles a b c →
      let Q := Y^(73/128 : ℝ)
      let R := Y^(ipSmallExponent a)
      let S := Y^(ipLargeExponent a)
      let D := (TwinH2.boxModuli Q).filter (fun d => ⌊Y^(499/1000 : ℝ)⌋₊ < d)
      ∀ g : ArithmeticFunction ℂ, OrderOneAt S g →
        weightedBlockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g ⌊4*Y^(b+c)⌋₊ ≤
          C*Y^(1+a)/(Real.log Y)^62

theorem highModulus_of_highWeightedBlock (h : HighWeightedBlockDispersionEstimate) :
    HighModulusFixedSplitBoxEstimate := by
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

theorem fixedSplit_of_highWeightedBlock (h : HighWeightedBlockDispersionEstimate) :
    FixedSplitBoxEstimate := fixedSplit_of_highModulus (highModulus_of_highWeightedBlock h)

#print axioms norm_sum_mul_sq_le_harmonic
#print axioms signed_error_sq_le_weighted_blocks
#print axioms fixedSplit_of_highWeightedBlock
end TwinH2.Linnik
