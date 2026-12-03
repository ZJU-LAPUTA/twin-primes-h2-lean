import H2SelectedMassTighter
import H2HighModuliAt
import H2WellFactorableHigh
import H2LinnikWeightedAt
import H2QTighterAngular
import H2QOriginalAudit

/-! Literal website H2 at distribution level 0.541. All sieve, Euler-product,
angular integral, normalization, boundary and limiting steps are proved.
Each theorem below explicitly displays its remaining analytic hypothesis.
None of those hypotheses is asserted unconditionally here. -/

open Filter Finset Real
open scoped BigOperators
open TwinH2.Dispersion

namespace TwinH2.BoxSum

theorem h2_of_fixed_split_0541
    (hd : FixedSplitBoxEstimateAt (541/1000 : ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  obtain ⟨R, hR, hM⟩ :=
    TwinH2.Iwaniec.prime_box_mass_of_fixed_split_tighter
      (θ := 541/1000) (by norm_num) (by norm_num) hd
      (1/10000) (by norm_num)
  exact h2_of_mass_bound_tighter_margin
    (K₀ := 4*(6603/10000:ℝ)/(541/1000:ℝ))
    (by norm_num) (by norm_num) hR (by norm_num) hM

theorem h2_of_high_modulus_0541
    (hd : HighModulusFixedSplitBoxEstimateAt (541/1000 : ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_fixed_split_0541
    (fixedSplit_of_highModulus_at (by norm_num : (499/1000:ℝ) ≤ 541/1000) hd)

theorem h2_of_well_factorable_0541
    (hd : WellFactorableBoxEstimateAt (541/1000 : ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  obtain ⟨R, hR, hM⟩ :=
    TwinH2.Iwaniec.prime_box_mass_of_well_factorable_tighter
      (θ := 541/1000) (by norm_num) (by norm_num) hd
      (1/10000) (by norm_num)
  exact h2_of_mass_bound_tighter_margin
    (K₀ := 4*(6603/10000:ℝ)/(541/1000:ℝ))
    (by norm_num) (by norm_num) hR (by norm_num) hM

theorem h2_of_high_well_factorable_0541
    (hd : HighModulusWellFactorableBoxEstimateAt (541/1000 : ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_well_factorable_0541 (wellFactorable_of_highModulus_at (by norm_num) hd)

theorem h2_of_grouped_split_0541
    (hd : GroupedSplitBoxEstimateAt (541/1000 : ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_well_factorable_0541
    (well_factorable_box_bound_of_grouped_split_at (by norm_num) hd)

theorem h2_of_high_weighted_block_0541
    (hd : TwinH2.Linnik.HighWeightedBlockDispersionEstimateAt (541/1000 : ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_high_modulus_0541 (TwinH2.Linnik.highModulus_of_highWeightedBlock_at hd)

/-- Exact conservative coefficient after all fixed main-term losses. -/
theorem budget_0541 :
    (4*(6603/10000:ℝ)/(541/1000)+1/1000)/2*
      (677419051/6616209600) =
        1789565681207791/7158738787200000 ∧
    (1789565681207791:ℝ)/7158738787200000 < 1/4 := by
  norm_num

end TwinH2.BoxSum

namespace TwinH2.Audit

theorem frozen_h2_from_high_modulus_0541
    (hd : HighModulusFixedSplitBoxEstimateAt (541/1000 : ℝ)) : FrozenOriginalH2 := by
  rw [frozen_statement_eq]
  exact TwinH2.BoxSum.h2_of_high_modulus_0541 hd

theorem frozen_h2_from_high_well_factorable_0541
    (hd : HighModulusWellFactorableBoxEstimateAt (541/1000 : ℝ)) : FrozenOriginalH2 := by
  rw [frozen_statement_eq]
  exact TwinH2.BoxSum.h2_of_high_well_factorable_0541 hd

theorem frozen_h2_from_grouped_split_0541
    (hd : GroupedSplitBoxEstimateAt (541/1000 : ℝ)) : FrozenOriginalH2 := by
  rw [frozen_statement_eq]
  exact TwinH2.BoxSum.h2_of_grouped_split_0541 hd

end TwinH2.Audit

#print axioms TwinH2.BoxSum.h2_of_fixed_split_0541
#print axioms TwinH2.BoxSum.h2_of_high_modulus_0541
#print axioms TwinH2.BoxSum.h2_of_well_factorable_0541
#print axioms TwinH2.BoxSum.h2_of_grouped_split_0541
#print axioms TwinH2.BoxSum.h2_of_high_weighted_block_0541
#print axioms TwinH2.BoxSum.budget_0541
#print axioms TwinH2.Audit.frozen_h2_from_high_modulus_0541
#print axioms TwinH2.Audit.frozen_h2_from_grouped_split_0541
#print axioms TwinH2.BoxSum.h2_of_high_well_factorable_0541
#print axioms TwinH2.Audit.frozen_h2_from_high_well_factorable_0541
