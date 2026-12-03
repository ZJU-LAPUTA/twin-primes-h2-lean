import H2SplitDistributionBFIAtom

/-! The original complex Fourier row on a fixed gcd class and one frequency sign. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8

namespace TwinH2.Linnik

def bfiSignedPhysicalRow (D U : Finset ℕ) (t H : ℕ) (μ : ℝ) (f : ℕ → ℂ)
    (positiveFrequency : Bool) (x : ShiftRow) : ℂ :=
  ∑ j ∈ U, if x.r*(t*j) ∈ D ∧ x.r*(t*x.s) ∈ D ∧ (t*j).gcd (t*x.s)=t then
    ∑ h ∈ Icc 1 H, f (t*j)*crtNonzeroFrequency μ (x.r*(t*j)) (x.r*(t*x.s)) x.p x.d
      (rowSign positiveFrequency*(h : ℤ))
  else 0

theorem bfiSignedPhysicalRow_empty (D U : Finset ℕ) (t : ℕ) (μ : ℝ) (f : ℕ → ℂ)
    (positiveFrequency : Bool) (x : ShiftRow) :
    bfiSignedPhysicalRow D U t 0 μ f positiveFrequency x=0 := by
  simp [bfiSignedPhysicalRow]

#print axioms bfiSignedPhysicalRow_empty

end TwinH2.Linnik

