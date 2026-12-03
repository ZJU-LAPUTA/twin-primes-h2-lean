import H2LinnikShortPeriod
import H2LinnikTruncation

/-! Rapid decay outside a finite window in the actual CRT period
and Fourier frequency. The two bumps can use the same reference scale M. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace TwinH2.Linnik

/-- For period L the surviving frequency satisfies |h| ≤ ceil(U L / M). -/
def commonFrequencyCutoff (U M : ℝ) (d1 d2 : ℕ) : ℕ :=
  ⌈U * (d1.lcm d2 : ℝ) / M⌉₊

/-- Take the whole finite signed frequency sum on long periods. On short periods
the full nonzero contribution is put into the rapidly decaying error. -/
def nonzeroWindowContribution (U M μ : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if U ≤ M / (d1.lcm d2 : ℝ) then 0 else
    (crtNonzeroTruncation μ d1 d2 n1 n2 (commonFrequencyCutoff U M d1 d2)).re

theorem nonzeroWindow_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U M μ : ℝ, 0 < U → 0 < M → M ≤ μ →
      ∀ d1 d2 n1 n2 : ℕ, 0 < d1 → 0 < d2 →
        |nonzeroPairContribution μ d1 d2 n1 n2 -
          nonzeroWindowContribution U M μ d1 d2 n1 n2| ≤ C/(1+U)^k := by
  obtain ⟨A,hA,hshort⟩ := nonzeroPairContribution_short_period k
  obtain ⟨B,hB,htail⟩ := crtNonzero_truncation_uniform k
  refine ⟨A+B,add_pos hA hB,fun U M μ hU hM hμ d1 d2 n1 n2 hd1 hd2 => ?_⟩
  let L : ℝ := d1.lcm d2
  have hL : 0 < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne'))
  have hscale : M/L ≤ μ/L := div_le_div_of_nonneg_right hμ hL.le
  have hmajor {C x : ℝ} (hC : 0 ≤ C) (hC' : C ≤ A+B) (hx : U ≤ x) :
      C/(1+x)^k ≤ (A+B)/(1+U)^k := by
    exact (div_le_div_of_nonneg_left hC (by positivity)
      (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl 1) hx) k)).trans
      (div_le_div_of_nonneg_right hC' (by positivity))
  by_cases hs : U ≤ M/L
  · rw [nonzeroWindowContribution,if_pos hs,sub_zero]
    exact (hshort μ (lt_of_lt_of_le hM hμ) d1 d2 n1 n2 hd1 hd2).trans
      (hmajor hA.le (by linarith) (hs.trans hscale))
  · rw [nonzeroWindowContribution,if_neg hs,nonzeroPairContribution,← Complex.sub_re]
    apply (Complex.abs_re_le_norm _).trans
    apply (htail μ (lt_of_lt_of_le hM hμ) d1 d2 hd1 hd2 n1 n2 _).trans
    apply hmajor hB.le (by linarith)
    calc
      U = (M/L)*(U*L/M) := by field_simp
      _ ≤ (M/L)*(commonFrequencyCutoff U M d1 d2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) (div_pos hM hL).le
      _ ≤ _ := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _)

private theorem commonWeightedPairSum_norm_le_constant (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ n ∈ Icc 1 S, ‖g n‖ ≤ 1)
    (hF : ∀ d1 ∈ D, ∀ d2 ∈ D, ∀ n1 ∈ P, ∀ n2 ∈ P, |F d1 d2 n1 n2| ≤ B) :
    ‖commonWeightedPairSum P D R S g keep F‖ ≤
      (P.card : ℝ)^2*(R : ℝ)^2*(S : ℝ)^2*B := by
  apply (commonWeightedPairSum_norm_le P D R S g keep F (fun _ _ => B) hg
    (fun _ _ => hB) hF).trans
  calc
    _ ≤ (P.card : ℝ)^2 * ∑ q ∈ Icc 1 R, ∑ _ ∈ Icc 1 S, ∑ _ ∈ Icc 1 S, (R : ℝ)*B := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum
      intro q hq
      have hqR : (q : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hq).2
      exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right hqR hB
    _ = _ := by simp; ring

/-- Uniform in the carrier, the coefficients, and an arbitrary modulus-pair mask. -/
theorem commonWeightedPairSum_window_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U M μ : ℝ, 0 < U → 0 < M → M ≤ μ →
      ∀ P D : Finset ℕ, ∀ R S : ℕ, (∀ d ∈ D, 0 < d) →
      ∀ g : ℕ → ℂ, (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) → ∀ keep : ℕ → ℕ → ℕ → Prop,
        ‖commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ) -
          commonWeightedPairSum P D R S g keep (nonzeroWindowContribution U M μ)‖ ≤
          (P.card : ℝ)^2*(R : ℝ)^2*(S : ℝ)^2*(C/(1+U)^k) := by
  obtain ⟨C,hC,hpoint⟩ := nonzeroWindow_error k
  refine ⟨C,hC,fun U M μ hU hM hμ P D R S hD g hg keep => ?_⟩
  let W := nonzeroWindowContribution U M μ
  let E := fun d1 d2 n1 n2 => nonzeroPairContribution μ d1 d2 n1 n2 - W d1 d2 n1 n2
  have he := commonWeightedPairSum_add P D R S g keep E W
  have hw : (fun d1 d2 n1 n2 => E d1 d2 n1 n2 + W d1 d2 n1 n2) =
      nonzeroPairContribution μ := by funext d1 d2 n1 n2; exact sub_add_cancel _ _
  rw [hw] at he
  change ‖commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ) -
    commonWeightedPairSum P D R S g keep W‖ ≤ _
  rw [he,add_sub_cancel_right]
  exact commonWeightedPairSum_norm_le_constant P D R S g keep E (by positivity) hg
    (fun d1 hd1 d2 hd2 n1 _ n2 _ => hpoint U M μ hU hM hμ d1 d2 n1 n2 (hD _ hd1) (hD _ hd2))

/-- On polynomial-sized carriers, the price of the complement of the window
is an arbitrary negative power, including for arbitrarily long periods. -/
theorem commonWeightedPairSum_window_power_saving (δ A : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ M μ : ℝ, 0 < M → M ≤ μ →
      ∀ P D : Finset ℕ, ∀ R S : ℕ, (P.card : ℝ) ≤ 2*Y → (R : ℝ) ≤ Y → (S : ℝ) ≤ Y →
      (∀ d ∈ D, 0 < d) → ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 S, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
        ‖commonWeightedPairSum P D R S g keep (nonzeroPairContribution μ) -
          commonWeightedPairSum P D R S g keep (nonzeroWindowContribution (Y^δ) M μ)‖ ≤
          K/Y^A := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((6+A)/δ)
  have hk' : 6+A ≤ δ*(k : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hk
    linarith
  obtain ⟨C,hC,hbound⟩ := commonWeightedPairSum_window_error k
  refine ⟨4*C,by positivity,fun Y hY M μ hM hμ P D R S hP hR hS hD g hg keep => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hp : Y^6 * Y^A ≤ (1+Y^δ)^k := by
    calc
      _ = Y^(6+A) := by rw [Real.rpow_add hY0]; norm_num
      _ ≤ Y^(δ*(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hY hk'
      _ = (Y^δ)^k := by rw [Real.rpow_mul hY0.le,Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) (by linarith) k
  have hv : (P.card : ℝ)^2*(R : ℝ)^2*(S : ℝ)^2 ≤ 4*Y^6 := by
    calc
      _ ≤ (2*Y)^2*Y^2*Y^2 := by gcongr
      _ = _ := by ring
  apply (hbound (Y^δ) M μ (Real.rpow_pos_of_pos hY0 δ) hM hμ P D R S hD g hg keep).trans
  apply (mul_le_mul_of_nonneg_right hv (show 0 ≤ C/(1+Y^δ)^k by positivity)).trans
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hY0 A)).mpr
  calc
    _ = ((4*C)*(Y^6*Y^A))/(1+Y^δ)^k := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hp (by positivity))

#print axioms nonzeroWindow_error
#print axioms commonWeightedPairSum_window_error
#print axioms commonWeightedPairSum_window_power_saving
end TwinH2.Linnik
