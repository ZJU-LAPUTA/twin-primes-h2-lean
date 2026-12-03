import H2WeakMass

/-!
# Choosing a modulus split at the well-factorable weight interface

The selected split may depend on the box angles. The analytic input remains
uniform before all angles and both factor weights. This module proves the
algebraic adapters and the sieve mass consequence; it does not prove that input.
In particular, it does not refactor arbitrary weights from a different split.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace TwinH2.Dispersion

/-- The signed estimate actually consumed by the finite Iwaniec family. -/
def WellFactorableBoxEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    ∀ w : ArithmeticFunction ℂ, WellFactorableOne (Y ^ θ) w →
      ‖∑ d ∈ boxModuli (Y ^ θ), w d * primeBoxDiscrepancy Y a b c d‖ ≤
        C * Y / (log Y) ^ 30

/-- A different, explicitly selected factorization of the same modulus level.
The constant and threshold precede the angles and the arbitrary factor weights. -/
def SelectedSplitBoxEstimateAt (θ : ℝ) (ρ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let Q := Y ^ θ
    let R := Y ^ (ρ a b c)
    let S := Y ^ (θ - ρ a b c)
    ∀ f g : ArithmeticFunction ℂ, OrderOneAt R f → OrderOneAt S g →
      ‖∑ t ∈ (rectangle R S).filter (fun t => t.1 * t.2 ∈ boxModuli Q),
        (f t.1 * g t.2) * primeBoxDiscrepancy Y a b c (t.1 * t.2)‖ ≤
          C * Y / (log Y) ^ 30

/-- Factor each well-factorable weight at the selected split, without changing
the estimate's uniform constant or adding factor rows. -/
theorem well_factorable_box_bound_of_selected_split_at {θ : ℝ}
    {ρ : ℝ → ℝ → ℝ → ℝ}
    (hρ : ∀ a b c : ℝ, h2BoxAngles a b c → 0 ≤ ρ a b c ∧ ρ a b c ≤ θ)
    (h : SelectedSplitBoxEstimateAt θ ρ) : WellFactorableBoxEstimateAt θ := by
  obtain ⟨C, hC, hbox⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1 : ℝ)] with Y hYbox hY
  intro a b c hang w hw
  obtain ⟨hsmall, hsmallθ⟩ := hρ a b c hang
  have hlarge : 0 ≤ θ - ρ a b c := sub_nonneg.mpr hsmallθ
  have hsplit : Y ^ θ = Y ^ (ρ a b c) * Y ^ (θ - ρ a b c) := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY)]
    congr 1
    ring
  obtain ⟨f, g, hf, hg, rfl⟩ := hw.2 _ _
    (Real.one_le_rpow hY hsmall) (Real.one_le_rpow hY hlarge) hsplit
  rw [convolution_rectangle _ _ _ hf hg]
  exact hYbox a b c hang f g hf hg

/-- The smaller side of the long-prime/complement grouping, with a fixed margin. -/
noncomputable def groupedSplitExponent (_a b c : ℝ) : ℝ :=
  min (max b c) (1 - max b c) - 1 / 100000

/-- Bounds follow from the actual expanded box-angle domain. -/
theorem groupedSplitExponent_bounds {a b c : ℝ} (hang : h2BoxAngles a b c) :
    (39499 / 100000 : ℝ) ≤ groupedSplitExponent a b c ∧
      groupedSplitExponent a b c ≤ (49999 / 100000 : ℝ) := by
  have hsum : a + b + c = 1 := hang.2.2.2.2
  have hmlo : (79 / 200 : ℝ) ≤ max b c := by
    have hb := le_max_left b c
    have hc := le_max_right b c
    linarith only [hang.2.1, hsum, hb, hc]
  have hmhi : max b c ≤ (13 / 25 : ℝ) := by
    apply max_le
    · linarith only [hang.1, hang.2.2.2.1, hsum]
    · linarith only [hang.1, hang.2.2.1, hsum]
  have hminlo : (79 / 200 : ℝ) ≤ min (max b c) (1 - max b c) :=
    le_min hmlo (by linarith only [hmhi])
  have hminhi : min (max b c) (1 - max b c) ≤ (1 / 2 : ℝ) := by
    by_cases h : max b c ≤ (1 / 2 : ℝ)
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith only [lt_of_not_ge h])
  dsimp only [groupedSplitExponent]
  constructor <;> linarith only [hminlo, hminhi]

/-- This premise uses the grouped split, not the original short-prime split. -/
def GroupedSplitBoxEstimateAt (θ : ℝ) : Prop :=
  SelectedSplitBoxEstimateAt θ groupedSplitExponent

theorem well_factorable_box_bound_of_grouped_split_at {θ : ℝ}
    (hθ : (1 / 2 : ℝ) ≤ θ) (h : GroupedSplitBoxEstimateAt θ) :
    WellFactorableBoxEstimateAt θ := by
  apply well_factorable_box_bound_of_selected_split_at (h := h)
  intro a b c hang
  have hb := groupedSplitExponent_bounds hang
  constructor <;> linarith only [hb.1, hb.2, hθ]

end TwinH2.Dispersion

namespace TwinH2.Iwaniec

open TwinH2.Dispersion

/-- The mass proof only needs the signed well-factorable estimate. No fixed
factorization is imposed here. The family cost is unchanged. -/
theorem prime_box_mass_of_well_factorable_at {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hd : WellFactorableBoxEstimateAt θ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
        (((boxTriples Y a b c).filter
          (fun t => (tripleProduct t - 2).Prime)).card : ℝ) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (661 / 1000 : ℝ) / θ + δ) / log Y) +
          R * Y / (log Y) ^ 6 := by
  obtain ⟨C, hC, hdist⟩ := hd
  intro δ hδ
  obtain ⟨ε, hε, hε8, hfamily⟩ :=
    exists_upper_family_box_main_sharp hθ hδ
  let L := exp (8 * (ε⁻¹) ^ 3)
  let R := L * (C + 212 + 32 * (1 / log 2 + 1))
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbudget := finite_family_error_log_six
    (by norm_num : (0 : ℝ) < 1 / 20) hθ hθ1 hC hL
  refine ⟨R, hR, ?_⟩
  filter_upwards [hdist, hfamily, hbudget, eventually_ge_atTop (4 : ℝ)]
    with Y hdistY hfamilyY hbudgetY hY4
  intro a b c hang
  let Q := Y ^ θ
  let H := ⌊(log Y) ^ (8 : ℕ)⌋₊
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have ha : (1 / 20 : ℝ) ≤ a := by linarith [hang.1]
  have hb : (1 / 20 : ℝ) ≤ b := by linarith [hang.2.2.1]
  have hc : (1 / 20 : ℝ) ≤ c := by linarith [hang.2.2.2.1]
  have hsum : a + b + c = 1 := hang.2.2.2.2
  obtain ⟨hcard, hw, hupper⟩ := hfamilyY
  have hP := odd_sieve_product_properties (Real.sqrt Q)
  have hz : ∀ p ∈ (oddSieveProduct (Real.sqrt Q)).primeFactors,
      (p : ℝ) < Real.sqrt Q := by
    intro p hp
    rw [hP.2.2] at hp
    exact (mem_oddSievePrimes.mp hp).2.2
  have hp := prime_box_upper_at_finset (upperTags Q ε) hY0 hsum
    (Real.rpow_pos_of_pos hY0 (1 / 20 : ℝ))
    (Real.rpow_le_rpow_of_exponent_le hY1 ha)
    (Real.rpow_le_rpow_of_exponent_le hY1 hb)
    (Real.rpow_le_rpow_of_exponent_le hY1 hc)
    hP.1 hz hbudgetY.1 hbudgetY.2.1
    (upperWeight Q ε) hw (hdistY a b c hang) (hupper a b c)
  have he := hbudgetY.2.2 a b c hsum (upperTags Q ε) hcard.le
  have hp' := hp.trans (add_le_add le_rfl he)
  rw [prime_box_at_sqrt_level hY4 hsum hθ1]
  exact hp'

theorem prime_box_mass_of_grouped_split_at {θ : ℝ}
    (hθ : (1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1) (hd : GroupedSplitBoxEstimateAt θ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
        (((boxTriples Y a b c).filter
          (fun t => (tripleProduct t - 2).Prime)).card : ℝ) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (661 / 1000 : ℝ) / θ + δ) / log Y) +
          R * Y / (log Y) ^ 6 := by
  exact prime_box_mass_of_well_factorable_at (by linarith only [hθ]) hθ1
    (well_factorable_box_bound_of_grouped_split_at hθ hd)

end TwinH2.Iwaniec

#print axioms TwinH2.Dispersion.well_factorable_box_bound_of_selected_split_at
#print axioms TwinH2.Dispersion.groupedSplitExponent_bounds
#print axioms TwinH2.Dispersion.well_factorable_box_bound_of_grouped_split_at
#print axioms TwinH2.Iwaniec.prime_box_mass_of_well_factorable_at
#print axioms TwinH2.Iwaniec.prime_box_mass_of_grouped_split_at
