import H2FiniteEuler
import TwinH2IwaniecSieve
import H2LevelAt
import H2QFamilyBudget

/-! The existing actual Iwaniec family and error payment, now with the
certified 6603/10000 finite Euler-product bound and a variable level. -/

open Filter Finset Real
open scoped BigOperators Topology

namespace TwinH2.Iwaniec
open TwinH2.Dispersion

/-- The genuine bounded family at level Y^theta has the required leading
constant, in total box-mass units. Every quantitative choice precedes all
three angle parameters. This theorem has no distribution assumption. -/
theorem exists_upper_family_box_main_tighter {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∀ᶠ Y : ℝ in atTop,
      let Q := Y ^ θ
      ((upperTags Q ε).card : ℝ) < exp (8 * (ε⁻¹) ^ 3) ∧
      (∀ t ∈ upperTags Q ε, WellFactorableOne Q (upperWeight Q ε t)) ∧
      ∀ a b c : ℝ,
        siftedBoxCount Y a b c (oddSieveProduct (Real.sqrt Q)) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (6603 / 10000 : ℝ) / θ + δ) / log Y) +
          ∑ t ∈ upperTags Q ε,
            totalBoxRow Y a b c Q (oddSieveProduct (Real.sqrt Q)) (upperWeight Q ε t) := by
  obtain ⟨τ, hτ, hmain⟩ := exists_odd_density_F2_main_tighter hθ hδ
  obtain ⟨ε, hε, hε8, hfamily⟩ := exists_upper_family_F2_loss hτ
  refine ⟨ε, hε, hε8, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hθ).eventually hfamily, hmain]
    with Y hfamily hmain
  dsimp only
  obtain ⟨hcard, hw, hbox⟩ := hfamily
  refine ⟨hcard, hw, ?_⟩
  intro a b c
  apply (hbox Y a b c).trans
  apply add_le_add _ le_rfl
  calc
    _ = ((boxTriples Y a b c).card : ℝ) *
        (oddDensity (Real.sqrt (Y ^ θ)) * (exp Real.eulerMascheroniConstant + τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)


/-- Correct total-mass main term plus a uniform log-six remainder. The actual
constructed family is eliminated, and R is fixed before Y and all box angles. -/
theorem prime_box_mass_of_fixed_split_tighter {θ : ℝ}
    (hθ : 21/100 ≤ θ) (hθ1 : θ ≤ 1) (hd : FixedSplitBoxEstimateAt θ) :
    ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
        (((boxTriples Y a b c).filter
          (fun t => (tripleProduct t - 2).Prime)).card : ℝ) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (6603 / 10000 : ℝ) / θ + δ) / log Y) +
          R * Y / (log Y) ^ 6 := by
  have hθ0 : 0 < θ := by linarith only [hθ]
  obtain ⟨C, hC, hdist⟩ := angular_box_bound_of_fixed_split_at hθ hd
  intro δ hδ
  obtain ⟨ε, hε, hε8, hfamily⟩ :=
    exists_upper_family_box_main_tighter hθ0 hδ
  let L := exp (8 * (ε⁻¹) ^ 3)
  let R := L * (C + 212 + 32 * (1 / log 2 + 1))
  have hL : 0 ≤ L := (Real.exp_pos _).le
  have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hbudget := finite_family_error_log_six
    (by norm_num : (0 : ℝ) < 1 / 20)
    hθ0
    hθ1 hC hL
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


end TwinH2.Iwaniec

#print axioms TwinH2.Iwaniec.exists_upper_family_box_main_tighter
#print axioms TwinH2.Iwaniec.prime_box_mass_of_fixed_split_tighter
