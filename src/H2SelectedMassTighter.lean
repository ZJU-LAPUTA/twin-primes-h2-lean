import H2TighterMass
import TwinH2IwaniecSelectedSplit

/-! The selected-split sieve mass theorem with the stronger finite Euler
certificate. The only analytic premise is the displayed well-factorable
or grouped-split signed estimate, which is not proved in this module. -/

open Filter Finset Real
open scoped BigOperators Topology

namespace TwinH2.Iwaniec

open TwinH2.Dispersion

/-- The mass proof only needs the signed well-factorable estimate. No fixed
factorization is imposed here. The family cost is unchanged. -/
theorem prime_box_mass_of_well_factorable_tighter {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hd : WellFactorableBoxEstimateAt θ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
        (((boxTriples Y a b c).filter
          (fun t => (tripleProduct t - 2).Prime)).card : ℝ) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (6603 / 10000 : ℝ) / θ + δ) / log Y) +
          R * Y / (log Y) ^ 6 := by
  obtain ⟨C, hC, hdist⟩ := hd
  intro δ hδ
  obtain ⟨ε, hε, hε8, hfamily⟩ :=
    exists_upper_family_box_main_tighter hθ hδ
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

theorem prime_box_mass_of_grouped_split_tighter {θ : ℝ}
    (hθ : (1 / 2 : ℝ) ≤ θ) (hθ1 : θ ≤ 1) (hd : GroupedSplitBoxEstimateAt θ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
        (((boxTriples Y a b c).filter
          (fun t => (tripleProduct t - 2).Prime)).card : ℝ) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (6603 / 10000 : ℝ) / θ + δ) / log Y) +
          R * Y / (log Y) ^ 6 := by
  exact prime_box_mass_of_well_factorable_tighter (by linarith only [hθ]) hθ1
    (well_factorable_box_bound_of_grouped_split_at hθ hd)

end TwinH2.Iwaniec


#print axioms TwinH2.Iwaniec.prime_box_mass_of_well_factorable_tighter
#print axioms TwinH2.Iwaniec.prime_box_mass_of_grouped_split_tighter
