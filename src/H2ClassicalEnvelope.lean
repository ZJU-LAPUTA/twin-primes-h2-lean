import H2PrimeMasks

/-!
# Uniform finite prime-convolution bounds and the classical scale envelope

The prime small-conductor input is proved, including the multiplier mask.
The geometric estimates below are uniform in the long coefficient sequence.
The final passage to a logarithmic asymptotic is kept in the next module.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open BombieriVinogradov.VaughanMeanValue

namespace TwinH2.CharacterBilinear

theorem setCoefficient_norm_le_one (S : Finset ℕ) (n : ℕ) :
    ‖setCoefficient S n‖ ≤ 1 := by
  unfold setCoefficient
  split_ifs <;> norm_num

/-- The small-conductor hypothesis in nonprincipalMean_bound is now supplied
by an unconditional uniform prime estimate and the proved mask cost. -/
theorem box_nonprincipalMean_bound {D B : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ c : ℝ, (39 / 100 : ℝ) ≤ c →
      ∀ a : ℕ → ℂ, ∀ A0 : ℝ, 0 ≤ A0 → (∀ n, ‖a n‖ ≤ A0) →
      ∀ M Q R : ℕ, 1 ≤ R → R ≤ Q →
        (Q : ℝ) ≤ Y ^ (1 / 2 : ℝ) → (R : ℝ) ≤ (Real.log Y) ^ B →
      nonprincipalMean a (setCoefficient (TwinH2.boxPrimes (Y ^ c)))
        M ⌊2 * Y ^ c⌋₊ Q ≤
        (1 + Real.log Q) ^ 2 *
          ((R : ℝ) * ((M : ℝ) * A0 * (C * Y ^ c / (Real.log Y) ^ D + 1)) +
            tailMajorant a (setCoefficient (TwinH2.boxPrimes (Y ^ c)))
              M ⌊2 * Y ^ c⌋₊ R Q) := by
  obtain ⟨C, hC, he⟩ := boxPrime_character_masked hD hB
  refine ⟨C, hC, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with Y hsw hY
  intro c hc a A0 hA0 ha M Q R hR hRQ hQY hRB
  have hYpos : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos hY
  apply nonprincipalMean_bound _ _ _ _ _ _ hR hRQ hA0 (by positivity) ha
  intro k hk d hd chi hchi
  have hsupport : TwinH2.boxPrimes (Y ^ c) ⊆ Icc 1 ⌊2 * Y ^ c⌋₊ := filter_subset _ _
  rw [coprimeMask_setCoefficient, positive_sum_setCoefficient _ _ _
    ((filter_subset _ _).trans hsupport) chi]
  have hkpos : 0 < k := (mem_Icc.mp hk).1
  have hkY : (k : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
    (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans hQY
  have hdpos : 0 < d := (mem_Icc.mp hd).1
  have hdB : (d : ℝ) ≤ (Real.log Y) ^ B :=
    (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans hRB
  exact hsw c hc k d hkpos hkY hdpos hdB chi (ne_of_mem_erase hchi)

theorem energyScale_le_sqrt_lengths (a : ℕ → ℂ) (S : Finset ℕ) (M N : ℕ)
    (ha : ∀ n, ‖a n‖ ≤ 1) :
    energyScale a (setCoefficient S) M N ≤ 36 * Real.sqrt M * Real.sqrt N := by
  have hEa : positiveCoefficientMass a M ≤ (M : ℝ) := by
    simpa using positive_mass_le a M 1 ha
  have hEb : positiveCoefficientMass (setCoefficient S) N ≤ (N : ℝ) := by
    simpa using positive_mass_le (setCoefficient S) N 1 (setCoefficient_norm_le_one S)
  unfold energyScale
  gcongr

theorem sqrt_product_le {M N : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hMN : (M : ℝ) * N ≤ 8 * Y) :
    Real.sqrt M * Real.sqrt N ≤ 3 * Real.sqrt Y := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M), Real.sq_sqrt (Nat.cast_nonneg N),
    mul_pow, Real.sq_sqrt hY]
  nlinarith

theorem sqrt_length_le {x Y : ℝ} (hY : 0 ≤ Y)
    (hx : x ≤ 4 * Y ^ (61 / 100 : ℝ)) :
    Real.sqrt x ≤ 2 * Y ^ (61 / 200 : ℝ) := by
  have hp : Y ^ (61 / 100 : ℝ) = (Y ^ (61 / 200 : ℝ)) ^ 2 := by
    rw [show (61 / 100 : ℝ) = (61 / 200 : ℝ) * 2 by norm_num,
      Real.rpow_mul hY, Real.rpow_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    x ≤ 4 * Y ^ (61 / 100 : ℝ) := hx
    _ = (2 * Y ^ (61 / 200 : ℝ)) ^ 2 := by rw [hp]; ring

/-- No exponent depends on c in this final tail envelope. -/
theorem tailMajorant_le_classical (a : ℕ → ℂ) (S : Finset ℕ) (M N R Q : ℕ)
    {Y : ℝ} (hY : 0 < Y) (hQ : 1 ≤ Q) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hMN : (M : ℝ) * N ≤ 8 * Y)
    (hM : (M : ℝ) ≤ 4 * Y ^ (61 / 100 : ℝ))
    (hN : (N : ℝ) ≤ 4 * Y ^ (61 / 100 : ℝ)) :
    tailMajorant a (setCoefficient S) M N R Q ≤
      648 * Y / (R : ℝ) + 432 * Y ^ (161 / 200 : ℝ) * (2 + Real.log Q) +
        216 * Q * Real.sqrt Y := by
  have hlog : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hprod := sqrt_product_le hY.le hMN
  have hsum : Real.sqrt M + Real.sqrt N ≤ 4 * Y ^ (61 / 200 : ℝ) := by
    linarith [sqrt_length_le hY.le hM, sqrt_length_le hY.le hN]
  have henergy : energyScale a (setCoefficient S) M N ≤ 108 * Real.sqrt Y := by
    apply (energyScale_le_sqrt_lengths a S M N ha).trans
    nlinarith
  have hpower : Real.sqrt Y * Y ^ (61 / 200 : ℝ) = Y ^ (161 / 200 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY]
    norm_num
  unfold tailMajorant
  calc
    _ ≤ (108 * Real.sqrt Y) *
        (6 * Real.sqrt Y / (R : ℝ) +
          4 * Y ^ (61 / 200 : ℝ) * (2 + Real.log Q) + 2 * Q) := by
      apply mul_le_mul henergy _ (by positivity) (by positivity)
      apply add_le_add _ le_rfl
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg R)
        nlinarith
      · exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = 648 * (Real.sqrt Y * Real.sqrt Y) / (R : ℝ) +
        432 * (Real.sqrt Y * Y ^ (61 / 200 : ℝ)) * (2 + Real.log Q) +
          216 * Q * Real.sqrt Y := by ring
    _ = _ := by rw [Real.mul_self_sqrt hY.le, hpower]

/-- Actual box endpoints satisfy the uniform geometry on the full collar. -/
theorem box_length_geometry {Y c : ℝ} {M : ℕ}
    (hY : 1 ≤ Y) (hc0 : (39 / 100 : ℝ) ≤ c) (hc1 : c ≤ (61 / 100 : ℝ))
    (hM : (M : ℝ) ≤ 4 * Y ^ (1 - c)) :
    (M : ℝ) * (⌊2 * Y ^ c⌋₊ : ℝ) ≤ 8 * Y ∧
      (M : ℝ) ≤ 4 * Y ^ (61 / 100 : ℝ) ∧
      (⌊2 * Y ^ c⌋₊ : ℝ) ≤ 4 * Y ^ (61 / 100 : ℝ) := by
  have hYpos : 0 < Y := by linarith
  have hN : (⌊2 * Y ^ c⌋₊ : ℝ) ≤ 2 * Y ^ c := Nat.floor_le (by positivity)
  have hp : Y ^ (1 - c) * Y ^ c = Y := by
    rw [← Real.rpow_add hYpos]
    simp
  have hMc : Y ^ (1 - c) ≤ Y ^ (61 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hNc : Y ^ c ≤ Y ^ (61 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY hc1
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ (4 * Y ^ (1 - c)) * (2 * Y ^ c) :=
        mul_le_mul hM hN (by positivity) (by positivity)
      _ = 8 * Y := by nlinarith [hp]
  · linarith
  · have hn0 : 0 ≤ Y ^ (61 / 100 : ℝ) := by positivity
    linarith

#print axioms box_nonprincipalMean_bound
#print axioms tailMajorant_le_classical
#print axioms box_length_geometry

end TwinH2.CharacterBilinear
