import H2LinnikSignedNonzeroAt
import H2TighterFinal

/-!
# Literal H2 conditional only on the displayed signed nonzero-frequency input

The analytic input below remains unproved.  This module certifies its
sufficiency after the two smooth scales, zero modes, principal residuals,
classical low range, sieve, quadrature, and original-statement bridge.
The input is stronger than an estimate only for the actual selected sieve
family: it still quantifies over every bounded second factor g.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open TwinH2.Linnik

namespace TwinH2.BoxSum

theorem h2_of_high_signed_nonzero_0541
    (h : HighSignedNonzeroEstimateAt (541/1000:ℝ)) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_high_modulus_0541
    (highModulus_of_highSignedNonzero_at (by norm_num) (by norm_num) h)

end TwinH2.BoxSum

namespace TwinH2.Audit

theorem frozen_h2_from_high_signed_nonzero_0541
    (h : HighSignedNonzeroEstimateAt (541/1000:ℝ)) : FrozenOriginalH2 := by
  rw [frozen_statement_eq]
  exact TwinH2.BoxSum.h2_of_high_signed_nonzero_0541 h

end TwinH2.Audit

#print axioms TwinH2.BoxSum.h2_of_high_signed_nonzero_0541
#print axioms TwinH2.Audit.frozen_h2_from_high_signed_nonzero_0541
