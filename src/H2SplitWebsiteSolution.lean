import H2SplitRotatedOffDiagonal
import H2SplitRotatedSite

/-! The weighted three-prime upper bound for step TwinPrimes.twin_primes.R2.H2. -/

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  TwinH2.Linnik.h2_of_rotated_finite_off_diagonal TwinH2.Linnik.rotated_finite_off_diagonal

#print axioms OMA.solution
