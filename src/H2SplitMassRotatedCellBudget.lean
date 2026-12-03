import H2SplitMassRotatedCells
import H2SplitMassRotatedLog70

/-! Local signed nonzero sums and their exact logarithmic assembly. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

def dyadicCellPairEnergy (P D : Finset ℕ) (R S i j : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M+
  dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) (2*M)

def dyadicCellPairNonzero (P D : Finset ℕ) (R S i j : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution M)).re+
  (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution (2*M))).re

theorem pair_energy_of_cell_bound (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ) (M B : ℝ)
    (h : ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
        dyadicCellPairEnergy P D R S i j g M ≤ B) :
    pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤
      ((Nat.log2 S+1 : ℕ) : ℝ)*(((Nat.log2 R+1 : ℕ) : ℝ)*(((Nat.log2 S+1 : ℕ) : ℝ)*B)) := by
  have hp : pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ i ∈ range (Nat.log2 R+1), ∑ j ∈ range (Nat.log2 S+1), dyadicCellPairEnergy P D R S i j g M := by
    simpa only [pairSmoothBlockEnergy,dyadicCellPairEnergy,sum_add_distrib,mul_add] using
      add_le_add (smooth_energy_le_dyadic_positive P D R S g M)
        (smooth_energy_le_dyadic_positive P D R S g (2*M))
  apply hp.trans (mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _i ∈ range (Nat.log2 R+1), ∑ _j ∈ range (Nat.log2 S+1), B :=
      sum_le_sum (fun i hi => sum_le_sum (fun j hj => h i hi j hj))
    _ = _ := by simp

theorem rotated_cell_energy_le_signed70 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u v w r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → u+v+w=1 →
      0 ≤ r → r ≤ u-1/1000 → 0 ≤ s → s ≤ 542/1000-u →
      ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)), ∀ g : ℕ → ℂ,
      (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) → ∀ i j : ℕ,
        dyadicCellPairEnergy (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ i j g (Y^(v+w)) ≤
        dyadicCellPairNonzero (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ i j g (Y^(v+w))+
          K*Y^(1+u)/(log Y)^70 := by
  obtain ⟨K,hK,hp⟩ := rotated_zero_and_principal_log70
  refine ⟨3*K+2,by positivity,?_⟩
  filter_upwards [hp,eventually_ge_atTop (1 : ℝ)] with Y hpay hY
  intro u v w r s hu hU hsum hr hru hs hsu D hD g hg i j
  let P := boxPrimes (Y^u)
  let R := ⌊Y^r⌋₊
  let S := ⌊Y^s⌋₊
  let M := Y^(v+w)
  let keep := rotatedCellKeep R i j
  let N (μ : ℝ) := (commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ)).re
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hM : 0 < M := Real.rpow_pos_of_pos hY₀ _
  have hrow (μ : ℝ) (hμ : 0 < μ) :
      dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) μ ≤
        N μ+(K*μ*Y^(2*u)+Y^(1+u))/(log Y)^70 := by
    obtain ⟨hz,hp'⟩ := hpay u r s hu hU hr hru hs hsu D hD g hg keep μ hμ
    have hz' := (Complex.re_le_norm _).trans hz
    have hp'' := (Complex.re_le_norm _).trans hp'
    rw [dyadic_cell_energy_three_modes,add_div]
    change _ ≤ (commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ)).re+_
    change (weightedCenteredZeroMode P D R S g keep μ).re ≤ _ at hz'
    change (commonWeightedPairSum P D R S g keep (principalPairRemainder μ)).re ≤ _ at hp''
    dsimp only [keep] at *
    linarith only [hz',hp'']
  have hpow : M*Y^(2*u)=Y^(1+u) := by
    dsimp only [M]
    rw [← Real.rpow_add hY₀]
    congr 1
    linarith
  apply (add_le_add (hrow M hM) (hrow (2*M) (by positivity))).trans_eq
  calc
    _ = N M + N (2*M) + (3*K*(M*Y^(2*u))+2*Y^(1+u))/(log Y)^70 := by ring
    _ = _ := by rw [hpow]; unfold dyadicCellPairNonzero; dsimp only [N,P,R,S,keep,M]; ring

/-- One inner Cauchy factor and the two sums over blocks use exactly three
logarithms. Seventy local logarithms therefore leave sixty-seven. -/
theorem dyadic_pair_log67 {R S Y V C M : ℝ} (hY : 1 ≤ log Y) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hRY : R ≤ Y) (hSY : S ≤ Y)
    (P D : Finset ℕ) (g : ℕ → ℂ)
    (h : ∀ i ∈ range (Nat.log2 ⌊R⌋₊+1), ∀ j ∈ range (Nat.log2 ⌊S⌋₊+1),
        dyadicCellPairEnergy P D ⌊R⌋₊ ⌊S⌋₊ i j g M ≤ C*V/(log Y)^70) :
    pairSmoothBlockEnergy P D R S g M ≤ (1/log 2+1)^3*C*V/(log Y)^67 := by
  rw [pairSmoothBlockEnergy_floor]
  apply (pair_energy_of_cell_bound P D _ _ g M _ h).trans
  have hL : 0 < log Y := by linarith
  have hR' := fg_log2_cost hR hRY hY
  have hS' := fg_log2_cost hS hSY hY
  have hκ : 0 ≤ 1/log 2+1 := by positivity
  calc
    _ ≤ ((1/log 2+1)*log Y)*(((1/log 2+1)*log Y)*(((1/log 2+1)*log Y)*(C*V/(log Y)^70))) := by gcongr
    _ = _ := by field_simp [hL.ne']

#print axioms pair_energy_of_cell_bound
#print axioms rotated_cell_energy_le_signed70
#print axioms dyadic_pair_log67
end TwinH2.Linnik
