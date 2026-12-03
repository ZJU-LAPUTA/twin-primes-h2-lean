import H2SplitMassRotatedZero
import H2SplitFouvryGruppRotation
import H2TighterFinal

/-! Direct rotated transfer for any prescribed modulus set. The full-domain
specialization keeps both small-axis coefficients independent of the common factor. -/

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

def RotatedSignedOn0541 (domain : ℝ → Finset ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(542/1000-u)) g →
      pairSignedNonzeroContribution (boxPrimes (Y^u)) (domain Y)
        ⌊Y^(u-1/1000)⌋₊ ⌊Y^(542/1000-u)⌋₊ g (Y^(a+max b c)) ≤
        C*Y^(1+u)/(log Y)^62

theorem rotated_signed_to_weighted_bound (domain : ℝ → Finset ℕ)
    (hsub : ∀ Y, domain Y ⊆ boxModuli (Y^(541/1000 : ℝ))) (h : RotatedSignedOn0541 domain) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ weight : ArithmeticFunction ℂ, WellFactorableOne (Y^(541/1000 : ℝ)) weight →
        ‖∑ d ∈ domain Y, weight d*primeBoxDiscrepancy Y a b c d‖ ≤ B*Y/(log Y)^30 := by
  obtain ⟨C,hC,hn⟩ := h
  obtain ⟨K,hK,he⟩ := rotated_pair_energy_le_signed_nonzero
  refine ⟨8*sqrt (C+K),by positivity,?_⟩
  filter_upwards [hn,he,eventually_ge_atTop (exp 1)] with Y hnY heY hY
  intro a b c hang weight hweight
  let u := min b c
  let w := max b c
  let r := u-1/1000
  let s := 542/1000-u
  let R := Y^r
  let S := Y^s
  let Q := Y^(541/1000 : ℝ)
  let D := domain Y
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ)<1)).trans_le hY
  have hY₀ : 0 < Y := zero_lt_one.trans hY1
  have hlog : 1 ≤ log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  obtain ⟨hu,hU,_,hsum⟩ := fg_min_long_data hang
  change 39/100 ≤ u at hu
  change u ≤ 455/1000 at hU
  change (a+w)+u=1 at hsum
  have he' : u+a+w=1 := by linarith only [hsum]
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hr' : r ≤ 1 := by dsimp only [r]; linarith
  have hR : 1 ≤ R := Real.one_le_rpow hY1.le hr
  have hS : 1 ≤ S := Real.one_le_rpow hY1.le hs
  have hQ : Q=R*S := by
    dsimp only [Q,R,S,r,s]
    rw [← Real.rpow_add hY₀]
    congr 1
    ring
  obtain ⟨f,g,hf,hg,hfg⟩ := hweight.2 R S hR hS hQ
  have hD : D ⊆ boxModuli Q := hsub Y
  have henergy := heY u a w r s hu hU he' hr le_rfl hs le_rfl D hD g (fun n _ => hg.2 n)
  have hnonzero := hnY a b c hang g hg
  have hpaid : pairSmoothBlockEnergy (boxPrimes (Y^u)) D R S g (Y^(a+w)) ≤
      (C+K)*Y^(1+u)/(log Y)^62 :=
    henergy.trans ((add_le_add hnonzero le_rfl).trans_eq (by ring))
  have hharm : 1+log R ≤ 4*(log Y)^2 := by
    dsimp only [R]
    rw [log_rpow hY₀]
    have := mul_le_mul_of_nonneg_right hr' (show 0 ≤ log Y by linarith)
    nlinarith [sq_nonneg (log Y-1)]
  have hrot := signed_error_le_of_smooth_blocks hY1 he' (add_nonneg hC hK)
    Q R S hR hharm D hD hf hg hpaid
  change ‖∑ d ∈ D, weight d*primeBoxDiscrepancy Y a b c d‖ ≤ _
  rw [hfg]
  simpa only [fg_smaller_long_prime Y a b c] using hrot

/-- Full odd modulus carrier, including the BV range within the signed energy. -/
def RotatedFullSignedNonzero0541 : Prop :=
  RotatedSignedOn0541 (fun Y => boxModuli (Y^(541/1000 : ℝ)))

theorem wellFactorable_of_rotated_full_signed (h : RotatedFullSignedNonzero0541) :
    WellFactorableBoxEstimateAt (541/1000) :=
  rotated_signed_to_weighted_bound _ (fun _ => fun _ hx => hx) h

theorem h2_of_rotated_full_signed_nonzero (h : RotatedFullSignedNonzero0541) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  TwinH2.BoxSum.h2_of_well_factorable_0541 (wellFactorable_of_rotated_full_signed h)

#print axioms rotated_signed_to_weighted_bound
#print axioms wellFactorable_of_rotated_full_signed
#print axioms h2_of_rotated_full_signed_nonzero

end TwinH2.Linnik
