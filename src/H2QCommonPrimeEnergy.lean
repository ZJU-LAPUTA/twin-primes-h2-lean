import H2QCommonHighAsymptotic
import H2QCommonLowSW
import H2QCommonPrimeAdapter

/-! Both low and high primitive conductors are paid for the literal original
short-prime box. The only scale gap is R ≤ Y^(a-delta), delta>0. -/

open Finset Real Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 2500000

namespace TwinH2.CommonModulusLS

open TwinH2.Linnik

theorem commonOuterEnergy_eq_primitiveDivisor (P : Finset ℕ) (S R : ℕ) :
    commonOuterEnergy S R (commonFinitePrimeEnergy P) =
      (1+Real.log S)^2 *
        ∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, primitiveDivisorCharacterEnergy P (h*q) := by
  unfold commonOuterEnergy
  congr 1
  apply sum_congr rfl
  intro h hh
  congr 1
  apply sum_congr rfl
  intro q hq
  unfold primitiveDivisorCharacterEnergy commonFinitePrimeEnergy
  ring

/-- Genuine unconditional common-q primitive divisor energy, with all constants
and thresholds selected before the angle and modulus cutoffs. -/
theorem common_boxPrime_character_energy_log62 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (R:ℝ) ≤ Y^(a-δ) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy (TwinH2.boxPrimes (Y^a)) (h*q)) ≤
        C*Y^(2*a)/(Real.log Y)^62 := by
  obtain ⟨Cl,hCl,hLow⟩ := common_low_prime_outer_log62
  refine ⟨Cl+commonHighConstant,add_pos hCl commonHighConstant_pos,?_⟩
  filter_upwards [hLow,common_high_primitive_outer_log62 δ hδ,eventually_ge_atTop (2:ℝ)]
    with Y hLow hHigh hY
  intro a S R ha hS hR hSY hRY hRcut
  have hY0 : 0 < Y := by linarith
  let X := Y^a
  let P := TwinH2.boxPrimes X
  let N : ℕ := ⌊2*X⌋₊
  let H := (Real.log Y)^100
  have hX : 0 < X := Real.rpow_pos_of_pos hY0 _
  have hP : P ⊆ Icc 1 N := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hN : (N:ℝ) ≤ 2*X := Nat.floor_le (by positivity)
  have hRX : (R:ℝ) ≤ X/(Y^δ) := by
    simpa only [Real.rpow_sub hY0] using hRcut
  have hlo :
      commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) ≤
        Cl*X^2/(Real.log Y)^62 :=
    hLow a S R ha hS hR hSY hRY
  have hhi :
      commonOuterEnergy S R
        (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) ≤
        commonHighConstant*X^2/(Real.log Y)^62 :=
    hHigh X S R N (commonFiniteCoefficient P) 0 hX.le hS hR hSY hRY hN hRX
      (fun n hn => commonFiniteCoefficient_norm P n)
  have htotal : commonOuterEnergy S R (commonFinitePrimeEnergy P) ≤
      (Cl+commonHighConstant)*X^2/(Real.log Y)^62 := by
    calc
      _ ≤ commonOuterEnergy S R (fun d =>
          commonLowEnergy H (commonFinitePrimeEnergy P) d +
            commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N d) :=
        commonOuterEnergy_mono S R (fun d => common_finite_energy_low_high P N hP H d)
      _ = commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) +
          commonOuterEnergy S R (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) :=
        commonOuterEnergy_add S R _ _
      _ ≤ Cl*X^2/(Real.log Y)^62+commonHighConstant*X^2/(Real.log Y)^62 :=
        add_le_add hlo hhi
      _ = _ := by ring
  have hpow : X^2 = Y^(2*a) := by
    dsimp [X]
    rw [pow_two,← Real.rpow_add hY0]
    congr 1
    ring
  rw [commonOuterEnergy_eq_primitiveDivisor P S R,hpow] at htotal
  exact htotal

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_boxPrime_character_energy_log62
