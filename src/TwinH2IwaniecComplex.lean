import TwinH2Shells
import MathlibNt.SieveTheory.LiLiuPrereqWFCommon

/-!
# Exact real-to-complex adapter for Iwaniec's constructed coefficients

The upstream definition bounds the original coefficient and both factors by one.
No support truncation, squarefree mask, or coefficient normalization is used here.
-/

namespace TwinH2.Iwaniec

open MathlibNt.SieveTheory.LiLiuPrereqWF

noncomputable def toComplex (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩

@[simp] theorem toComplex_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    toComplex f n = (f n : ℂ) := rfl

theorem toComplex_mul (f g : ArithmeticFunction ℝ) :
    toComplex (f * g) = toComplex f * toComplex g := by
  ext n
  change (((f * g) n : ℝ) : ℂ) = (toComplex f * toComplex g) n
  simp [ArithmeticFunction.mul_apply]

theorem toComplex_orderOne {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hb : BoundedOne f) (hs : SupportedAt f Q) :
    OrderOneAt Q (toComplex f) := by
  constructor
  · intro n hn
    have hz : f n = 0 := by
      by_contra h
      exact (not_le_of_gt hn) (hs n h)
    simp only [toComplex_apply, hz, Complex.ofReal_zero]
  · intro n
    simpa only [toComplex_apply, Complex.norm_real, Real.norm_eq_abs] using hb n

/-- The source's common weight satisfies the precise complex order-one definition
used by the H2 distribution estimate, at the identical real level. -/
theorem toComplex_wellFactorable {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : WellFactorable f Q) : WellFactorableOne Q (toComplex f) := by
  refine ⟨toComplex_orderOne hf.2.1 hf.2.2.1, ?_⟩
  intro A B hA hB hAB
  obtain ⟨a, b, ha, haA, hb, hbB, hab⟩ := hf.2.2.2 A B hA hB hAB.symm
  refine ⟨toComplex a, toComplex b, toComplex_orderOne ha haA,
    toComplex_orderOne hb hbB, ?_⟩
  rw [hab, toComplex_mul]

end TwinH2.Iwaniec

#print axioms TwinH2.Iwaniec.toComplex_wellFactorable
