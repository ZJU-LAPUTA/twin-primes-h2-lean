import H2QCommonHighPrimitive
import H2QCommonLowPrimitive

/-! The common coefficient sequence is literally the indicator of the original
finite prime set. All conductor sums use this same sequence. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open TwinH2.Linnik

noncomputable def commonFiniteCoefficient (P : Finset ℕ) (n : ℤ) : ℂ :=
  if n.toNat ∈ P then 1 else 0

theorem commonFiniteCoefficient_norm (P : Finset ℕ) (n : ℤ) :
    ‖commonFiniteCoefficient P n‖ ≤ 1 := by
  unfold commonFiniteCoefficient
  split_ifs <;> norm_num

/-- Exact positive-integer interval transport, with no endpoint or support error. -/
theorem common_finite_character_eq_interval (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    finitePrimeCharacterSum P q χ =
      intervalCharacterSum (commonFiniteCoefficient P) 0 N q χ := by
  have hs :
      (∑ p ∈ Icc 1 N, if p ∈ P then χ (p : ZMod q) else 0) =
        intervalCharacterSum (commonFiniteCoefficient P) 0 N q χ := by
    unfold intervalCharacterSum
    refine sum_bij (fun p _ => (p:ℤ)) ?_ ?_ ?_ ?_
    · intro p hp
      have hp' := mem_Icc.mp hp
      apply mem_Ioc.mpr
      constructor
      · exact_mod_cast hp'.1
      · simpa only [zero_add] using (Int.ofNat_le.mpr hp'.2)
    · intro p hp r hr he
      exact_mod_cast he
    · intro n hn
      have hn' := mem_Ioc.mp hn
      have hn0 : 0 ≤ n := le_of_lt hn'.1
      refine ⟨n.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hn0⟩
      · have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
        omega
      · exact Int.toNat_le.mpr (by simpa only [zero_add] using hn'.2)
    · intro p hp
      simp [commonFiniteCoefficient]
  calc
    _ = ∑ p ∈ (Icc 1 N).filter (fun p => p ∈ P), χ (p : ZMod q) := by
      have he : (Icc 1 N).filter (fun p => p ∈ P) = P := by
        ext p
        simp only [mem_filter]
        exact ⟨fun hp => hp.2,fun hp => ⟨hP hp,hp⟩⟩
      rw [he]
      rfl
    _ = ∑ p ∈ Icc 1 N, if p ∈ P then χ (p : ZMod q) else 0 := sum_filter _ _
    _ = _ := hs

theorem common_finite_energy_le_interval (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) (d : ℕ) :
    commonFinitePrimeEnergy P d ≤
      commonPrimitiveEnergy (commonFiniteCoefficient P) 0 N d := by
  unfold commonFinitePrimeEnergy commonPrimitiveEnergy
  calc
    _ = ∑ χ ∈ (primitiveCharacters d).erase 1,
        ‖intervalCharacterSum (commonFiniteCoefficient P) 0 N d χ‖^2 := by
      apply sum_congr rfl
      intro χ hχ
      rw [common_finite_character_eq_interval P N hP d χ]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => by positivity)

theorem common_finite_energy_low_high (P : Finset ℕ) (N : ℕ)
    (hP : P ⊆ Icc 1 N) (H : ℝ) (d : ℕ) :
    commonFinitePrimeEnergy P d ≤
      commonLowEnergy H (commonFinitePrimeEnergy P) d +
        commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N d := by
  by_cases hd : (d:ℝ) ≤ H
  · have hh : ¬ H < (d:ℝ) := not_lt.mpr hd
    simp only [commonLowEnergy,if_pos hd,commonHighPrimitiveEnergy,if_neg hh,add_zero]
    exact le_rfl
  · have hh : H < (d:ℝ) := lt_of_not_ge hd
    simp only [commonLowEnergy,if_neg hd,commonHighPrimitiveEnergy,if_pos hh,zero_add]
    exact common_finite_energy_le_interval P N hP d

noncomputable def commonOuterEnergy (S R : ℕ) (E : ℕ → ℝ) : ℝ :=
  (1+Real.log S)^2 *
    (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
      ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, E d)

theorem commonOuterEnergy_mono (S R : ℕ) {E F : ℕ → ℝ}
    (hEF : ∀ d, E d ≤ F d) :
    commonOuterEnergy S R E ≤ commonOuterEnergy S R F := by
  unfold commonOuterEnergy
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum (fun d hd => hEF d)

theorem commonOuterEnergy_add (S R : ℕ) (E F : ℕ → ℝ) :
    commonOuterEnergy S R (fun d => E d+F d) =
      commonOuterEnergy S R E + commonOuterEnergy S R F := by
  unfold commonOuterEnergy
  simp only [sum_add_distrib,mul_add]

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_finite_character_eq_interval
#print axioms TwinH2.CommonModulusLS.common_finite_energy_low_high
