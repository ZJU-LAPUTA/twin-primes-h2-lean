import H2PBoxBridge
import H2ClassicalConvolutionBV
import TwinH2FixedSplit

/-! The unconditional classical distribution theorem for the original
three-prime boxes. The residue, coprime main term, multiplicities and uniform
angle quantifiers are those of TwinH2Shells. The level stays below one half. -/

open Filter Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.CharacterBilinear

noncomputable def twoOrOneUnit (d : ℕ) : (ZMod d)ˣ :=
  if h : Nat.Coprime 2 d then ZMod.unitOfCoprime 2 h else 1

/-- An unconditional ordinary mean for the literal original discrepancy.
The constant and the scale threshold precede all three box angles. -/
theorem primeBoxDiscrepancy_bv {A eps : ℝ} (hA : 0 ≤ A)
    (heps : 0 < eps) (heps1 : eps < (1/2:ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a b c : ℝ, h2BoxAngles a b c →
        (∑ d ∈ TwinH2.boxModuli (Y^((1/2:ℝ)-eps)),
          ‖TwinH2.primeBoxDiscrepancy Y a b c d‖) ≤
            K*Y/(Real.log Y)^A := by
  obtain ⟨K,hK,he⟩ := uniform_prime_convolution_ap_bv hA heps heps1
  refine ⟨K,hK,?_⟩
  filter_upwards [he,primePairCoefficient_norm_uniform,
    eventually_ge_atTop (2:ℝ)] with Y hdist hpair hY
  intro a b c hang
  rcases hang with ⟨ha0,ha1,hb0,hc0,hsum⟩
  have hY0 : 0 < Y := by linarith
  have hc1 : c ≤ (61/100:ℝ) := by linarith
  have hab : a+b = 1-c := by linarith
  let M : ℕ := ⌊4*Y^(a+b)⌋₊
  have hM : (M:ℝ) ≤ 4*Y^(1-c) := by
    dsimp [M]
    rw [hab]
    exact Nat.floor_le (by positivity)
  have hα : ∀ n, ‖primePairCoefficient (Y^a) (Y^b) n‖ ≤ 1 :=
    hpair a b ha1 hb0
  have hmain := hdist c hc0 hc1 (primePairCoefficient (Y^a) (Y^b))
    hα M hM twoOrOneUnit
  calc
    _ = ∑ d ∈ TwinH2.boxModuli (Y^((1/2:ℝ)-eps)),
        ‖valueConvolutionDefect (primePairCoefficient (Y^a) (Y^b))
          (setCoefficient (TwinH2.boxPrimes (Y^c))) M ⌊2*Y^c⌋₊ d
          (twoOrOneUnit d)‖ := by
      apply sum_congr rfl
      intro d hd
      have hd2 : Nat.Coprime 2 d := (mem_filter.mp hd).2.symm
      rw [twoOrOneUnit,dif_pos hd2,
        primeBoxDiscrepancy_eq_unitDefect hY0 a b c M d le_rfl hd2]
    _ ≤ ∑ d ∈ Icc 1 ⌊Y^((1/2:ℝ)-eps)⌋₊,
        ‖valueConvolutionDefect (primePairCoefficient (Y^a) (Y^b))
          (setCoefficient (TwinH2.boxPrimes (Y^c))) M ⌊2*Y^c⌋₊ d
          (twoOrOneUnit d)‖ := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => norm_nonneg _)
    _ ≤ _ := hmain

#print axioms primeBoxDiscrepancy_bv
#check primeBoxDiscrepancy_bv

end TwinH2.CharacterBilinear
