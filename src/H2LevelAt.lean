import TwinH2FixedSplit

/-! A variable distribution level considered independently of the certified
73/128 reduction. This module only adapts the exact signed fixed split to
well-factorable weights; it does not prove a distribution estimate. -/

open Finset Filter Real
open scoped BigOperators

namespace TwinH2.Dispersion

noncomputable section

def ipLargeExponentAt (θ a : ℝ) : ℝ := θ-a+1/1000

def FixedSplitBoxEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let Q := Y^θ
    let R := Y^(ipSmallExponent a)
    let S := Y^(ipLargeExponentAt θ a)
    ∀ f g : ArithmeticFunction ℂ, OrderOneAt R f → OrderOneAt S g →
      ‖∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
        (f t.1*g t.2) * primeBoxDiscrepancy Y a b c (t.1*t.2)‖ ≤ C*Y/(log Y)^30

theorem angular_box_bound_of_fixed_split_at {θ : ℝ}
    (hθ : 21/100 ≤ θ) (h : FixedSplitBoxEstimateAt θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ w : ArithmeticFunction ℂ, WellFactorableOne (Y^θ) w →
        ‖∑ d ∈ boxModuli (Y^θ), w d * primeBoxDiscrepancy Y a b c d‖ ≤
          C*Y/(log Y)^30 := by
  obtain ⟨C,hC,hbox⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with Y hYbox hY
  intro a b c hang w hw
  have hsmall : 0 ≤ ipSmallExponent a := by
    dsimp only [ipSmallExponent]
    linarith only [hang.1]
  have hlarge : 0 ≤ ipLargeExponentAt θ a := by
    dsimp only [ipLargeExponentAt]
    linarith only [hθ, hang.2.1]
  have hsum : ipSmallExponent a+ipLargeExponentAt θ a=θ := by
    dsimp only [ipSmallExponent,ipLargeExponentAt]
    ring
  have hsplit : Y^θ =
      Y^(ipSmallExponent a)*Y^(ipLargeExponentAt θ a) := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY), hsum]
  obtain ⟨f,g,hf,hg,rfl⟩ := hw.2 _ _ (Real.one_le_rpow hY hsmall)
    (Real.one_le_rpow hY hlarge) hsplit
  rw [convolution_rectangle _ _ _ hf hg]
  exact hYbox a b c hang f g hf hg

#print axioms angular_box_bound_of_fixed_split_at

end
end TwinH2.Dispersion
