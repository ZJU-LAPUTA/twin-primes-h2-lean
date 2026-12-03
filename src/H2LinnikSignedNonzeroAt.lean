import H2LinnikEnergySplit
import H2LinnikZeroPayment
import H2PrincipalErrors
import H2LinnikSmoothBound

/-!
# A single signed nonzero-frequency sufficient target

All zero frequencies and principal residuals are paid by proved estimates.
Only the real part of the whole weighted nonzero sum, at the two actual
smooth scales M and 2M, remains as a hypothesis.  This is sufficient for
distribution; no equivalence or proof of that hypothesis is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

def pairSignedNonzeroContribution (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  (commonWeightedPairSum P D R S g (fun _ _ _ => True)
    (nonzeroPairContribution M)).re +
  (commonWeightedPairSum P D R S g (fun _ _ _ => True)
    (nonzeroPairContribution (2*M))).re

/-- The remaining sum is signed. Both carriers, the common q, complex g
and its conjugate, and the two smooth scales are retained literally. -/
def HighSignedNonzeroEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ a b c : ℝ, h2BoxAngles a b c →
      let Q := Y^θ
      let R := Y^(ipSmallExponent a)
      let S := Y^(ipLargeExponentAt θ a)
      let D := (TwinH2.boxModuli Q).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
      ∀ g : ArithmeticFunction ℂ, OrderOneAt S g →
        pairSignedNonzeroContribution (TwinH2.boxPrimes (Y^a)) D
          ⌊R⌋₊ ⌊S⌋₊ g (Y^(b+c)) ≤ C*Y^(1+a)/(log Y)^62

/-- Uniformly in the fixed-split angles, only the literal signed nonzero
sum remains after subtracting the proved lower-order terms. -/
theorem pairSmoothBlockEnergy_le_signed_nonzero_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ θ a b c : ℝ, (499/1000:ℝ) ≤ θ → θ ≤ 73/128 →
        h2BoxAngles a b c →
        let Q := Y^θ
        let R := Y^(ipSmallExponent a)
        let S := Y^(ipLargeExponentAt θ a)
        let D := (TwinH2.boxModuli Q).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
        ∀ g : ArithmeticFunction ℂ, OrderOneAt S g →
          pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) ≤
            pairSignedNonzeroContribution (TwinH2.boxPrimes (Y^a)) D
              ⌊R⌋₊ ⌊S⌋₊ g (Y^(b+c)) + K*Y^(1+a)/(log Y)^62 := by
  obtain ⟨K,hK,hzero⟩ := weightedCenteredZeroMode_box_log62 (1/1000:ℝ) (by norm_num)
  refine ⟨3*K+2,by positivity,?_⟩
  filter_upwards [hzero,principal_pair_sum_log_sixtytwo,
    eventually_ge_atTop (2:ℝ)] with Y hzero hprincipal hY
  intro θ a b c hθlow hθhigh hang
  dsimp only
  intro g hg
  have hY1 : 1 < Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hsum : a+b+c=1 := hang.2.2.2.2
  let r := ipSmallExponent a
  let s := ipLargeExponentAt θ a
  let R := ⌊Y^r⌋₊
  let S := ⌊Y^s⌋₊
  let P := TwinH2.boxPrimes (Y^a)
  let D := (TwinH2.boxModuli (Y^θ)).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
  let M := Y^(b+c)
  have hr0 : 0 ≤ r := by dsimp [r,ipSmallExponent]; linarith [hang.1]
  have hr1 : r ≤ 1 := by dsimp [r,ipSmallExponent]; linarith [hang.2.1]
  have hs0 : 0 ≤ s := by dsimp [s,ipLargeExponentAt]; linarith [hang.2.1]
  have hs1 : s ≤ 1 := by dsimp [s,ipLargeExponentAt]; linarith [hang.1]
  have hrs : r+s=θ := by dsimp [r,s,ipSmallExponent,ipLargeExponentAt]; ring
  have hRreal : 1 ≤ Y^r := Real.one_le_rpow hY1.le hr0
  have hSreal : 1 ≤ Y^s := Real.one_le_rpow hY1.le hs0
  have hR : 1 ≤ R := Nat.le_floor (by simpa using hRreal)
  have hS : 1 ≤ S := Nat.le_floor (by simpa using hSreal)
  have hRY : (R:ℝ) ≤ Y := by
    apply (Nat.floor_le (Real.rpow_nonneg hY0.le r)).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1.le hr1
  have hSY : (S:ℝ) ≤ Y := by
    apply (Nat.floor_le (Real.rpow_nonneg hY0.le s)).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1.le hs1
  have hRcut : (R:ℝ) ≤ Y^(a-1/1000) := by
    simpa only [R,r,ipSmallExponent] using Nat.floor_le (Real.rpow_nonneg hY0.le r)
  have hM : 0 < M := Real.rpow_pos_of_pos hY0 _
  have hM2 : 0 < 2*M := by positivity
  have hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2 := by
    intro d hd
    have hd' := mem_filter.mp (mem_filter.mp hd).1
    exact ⟨(mem_Icc.mp hd'.1).1,hd'.2⟩
  have hDY : ∀ d ∈ D, (d:ℝ) ≤ Y^θ := by
    intro d hd
    have hd' := mem_filter.mp (mem_filter.mp hd).1
    have hh : (d:ℝ) ≤ (⌊Y^θ⌋₊:ℝ) := by exact_mod_cast (mem_Icc.mp hd'.1).2
    exact hh.trans (Nat.floor_le (Real.rpow_nonneg hY0.le θ))
  have hgn : ∀ n ∈ Icc 1 S, ‖g n‖ ≤ 1 := fun n _ => hg.2 n
  have hZ1 := hzero a θ M S R hang.1 hθhigh hM hS hR hSY hRY hRcut
    D hDY g hgn (fun _ _ _ => True)
  have hZ2 := hzero a θ (2*M) S R hang.1 hθhigh hM2 hS hR hSY hRY hRcut
    D hDY g hgn (fun _ _ _ => True)
  have hP1 := hprincipal a r s hang.2.1 hr0 hs0 (hrs.symm ▸ hθhigh)
    M hM D hD g hgn (fun _ _ _ => True)
  have hP2 := hprincipal a r s hang.2.1 hr0 hs0 (hrs.symm ▸ hθhigh)
    (2*M) hM2 D hD g hgn (fun _ _ _ => True)
  have hpower : M*Y^(2*a)=Y^(1+a) := by
    dsimp only [M]
    rw [← Real.rpow_add hY0]
    congr 1
    linarith
  have hE1 := smoothWeightedBlockEnergy_le_two_norms_signed_nonzero P D R S g M
  have hE2 := smoothWeightedBlockEnergy_le_two_norms_signed_nonzero P D R S g (2*M)
  rw [pairSmoothBlockEnergy_floor]
  change pairSmoothBlockEnergy P D (R:ℝ) (S:ℝ) g M ≤
    pairSignedNonzeroContribution P D R S g M+(3*K+2)*Y^(1+a)/(log Y)^62
  unfold pairSmoothBlockEnergy
  calc
    _ ≤ (‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) M‖+
          (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M)).re+
          ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder M)‖)+
        (‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) (2*M)‖+
          (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution (2*M))).re+
          ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder (2*M))‖) :=
      add_le_add hE1 hE2
    _ ≤ (K*M*Y^(2*a)/(log Y)^62+
          (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M)).re+
          Y^(1+a)/(log Y)^62)+
        (K*(2*M)*Y^(2*a)/(log Y)^62+
          (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution (2*M))).re+
          Y^(1+a)/(log Y)^62) :=
      add_le_add (add_le_add (add_le_add hZ1 le_rfl) hP1)
        (add_le_add (add_le_add hZ2 le_rfl) hP2)
    _ = _ := by
      unfold pairSignedNonzeroContribution
      have hp1 : K*M*Y^(2*a)=K*Y^(1+a) := by rw [mul_assoc,hpower]
      have hp2 : K*(2*M)*Y^(2*a)=2*K*Y^(1+a) := by
        calc
          _ = 2*K*(M*Y^(2*a)) := by ring
          _ = _ := by rw [hpower]
      rw [hp1,hp2]
      ring

theorem highSmooth_of_highSignedNonzero_at {θ : ℝ}
    (hθlow : 499/1000 ≤ θ) (hθhigh : θ ≤ 73/128)
    (h : HighSignedNonzeroEstimateAt θ) : HighSmoothWeightedBlockEstimateAt θ := by
  obtain ⟨C,hC,hnonzero⟩ := h
  obtain ⟨K,hK,herror⟩ := pairSmoothBlockEnergy_le_signed_nonzero_error
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  filter_upwards [hnonzero,herror] with Y hn he
  intro a b c hang
  dsimp only
  intro g hg
  calc
    _ ≤ pairSignedNonzeroContribution (TwinH2.boxPrimes (Y^a))
        ((TwinH2.boxModuli (Y^θ)).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊<d))
        ⌊Y^(ipSmallExponent a)⌋₊ ⌊Y^(ipLargeExponentAt θ a)⌋₊ g (Y^(b+c))+
        K*Y^(1+a)/(log Y)^62 := he θ a b c hθlow hθhigh hang g hg
    _ ≤ C*Y^(1+a)/(log Y)^62+K*Y^(1+a)/(log Y)^62 :=
      add_le_add (hn a b c hang g hg) le_rfl
    _ = _ := by ring

theorem highModulus_of_highSignedNonzero_at {θ : ℝ}
    (hθlow : 499/1000 ≤ θ) (hθhigh : θ ≤ 73/128)
    (h : HighSignedNonzeroEstimateAt θ) : HighModulusFixedSplitBoxEstimateAt θ :=
  highModulus_of_highSmoothWeightedBlock_at
    (highSmooth_of_highSignedNonzero_at hθlow hθhigh h)

theorem fixedSplit_of_highSignedNonzero_at {θ : ℝ}
    (hθlow : 499/1000 ≤ θ) (hθhigh : θ ≤ 73/128)
    (h : HighSignedNonzeroEstimateAt θ) : FixedSplitBoxEstimateAt θ :=
  fixedSplit_of_highModulus_at hθlow
    (highModulus_of_highSignedNonzero_at hθlow hθhigh h)

#print axioms pairSmoothBlockEnergy_le_signed_nonzero_error
#print axioms highSmooth_of_highSignedNonzero_at
#print axioms highModulus_of_highSignedNonzero_at
#print axioms fixedSplit_of_highSignedNonzero_at
end TwinH2.Linnik
