import H2LinnikIdentity

/-!
# Removing the long prime coefficient by Cauchy--Schwarz

This file proves the exact reduction to a quadratic dispersion energy.
It does not prove that energy is small. Its final sufficient estimate is an
explicit hypothesis, with the required exponent and all centering terms shown.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions

namespace TwinH2.Linnik

def dispersionEnergy (P D : Finset ℕ) (w : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖kernel P D w m‖ ^ 2

theorem dispersionEnergy_nonneg (P D : Finset ℕ) (w : ℕ → ℂ) (M : ℕ) :
    0 ≤ dispersionEnergy P D w M := sum_nonneg (fun _ _ => sq_nonneg _)

theorem norm_sum_mul_sq_le (S : Finset ℕ) (u v : ℕ → ℂ) :
    ‖∑ m ∈ S, u m * v m‖ ^ 2 ≤
      (∑ m ∈ S, ‖u m‖ ^ 2) * ∑ m ∈ S, ‖v m‖ ^ 2 := by
  have hn : ‖∑ m ∈ S, u m * v m‖ ≤ ∑ m ∈ S, ‖u m‖ * ‖v m‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun m => u m * v m)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun m => ‖u m‖) (fun m => ‖v m‖))

/-- Unconditional finite Cauchy reduction. No absolute values have been
inserted inside the short-prime/modulus kernel. -/
theorem signed_error_sq_le_dispersion {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (D : Finset ℕ) (w : ℕ → ℂ) :
    ‖∑ d ∈ D, w d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ^ 2 ≤
      4 * M * dispersionEnergy (TwinH2.boxPrimes (Y^a)) D w M := by
  rw [signed_error_eq_long_pair hY a b c M hM D w]
  apply (norm_sum_mul_sq_le _ _ _).trans
  exact mul_le_mul_of_nonneg_right
    (primePairCoefficient_energy_le (Real.rpow_nonneg hY.le _)
      (Real.rpow_nonneg hY.le _) M)
    (dispersionEnergy_nonneg _ _ _ _)

/-- The long coefficient energy is uniformly at most 16 Y^(1-a). -/
theorem signed_error_sq_le_box_dispersion {Y a b c : ℝ} (hY : 0 < Y)
    (hsum : a+b+c=1) (D : Finset ℕ) (w : ℕ → ℂ) :
    ‖∑ d ∈ D, w d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ^ 2 ≤
      16 * Y^(1-a) *
        dispersionEnergy (TwinH2.boxPrimes (Y^a)) D w ⌊4*Y^(b+c)⌋₊ := by
  rw [signed_error_eq_long_pair hY a b c _ le_rfl D w]
  apply (norm_sum_mul_sq_le _ _ _).trans
  exact mul_le_mul_of_nonneg_right (long_prime_pair_energy hY hsum)
    (dispersionEnergy_nonneg _ _ _ _)

theorem norm_sub_sq_exact (z v : ℂ) :
    ‖z-v‖^2 = ‖z‖^2 - 2*(z*conj v).re + ‖v‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The three classical dispersion terms are retained with the exact mixed
sign. The middle term is a real part, not its absolute-value majorant. -/
theorem dispersionEnergy_expand (P D : Finset ℕ) (w : ℕ → ℂ) (M : ℕ) :
    dispersionEnergy P D w M =
      (∑ m ∈ Icc 1 M, ‖residueKernel P D w m‖ ^ 2) -
        2 * (∑ m ∈ Icc 1 M,
          (residueKernel P D w m * conj (coprimeKernel P D w m)).re) +
        ∑ m ∈ Icc 1 M, ‖coprimeKernel P D w m‖ ^ 2 := by
  unfold dispersionEnergy
  simp only [kernel_eq_residue_sub_coprime, norm_sub_sq_exact,
    sum_add_distrib, sum_sub_distrib, ← mul_sum]

/-- This is a sufficient bound, not an asserted theorem about the energy.
For the original fixed split one takes D = boxModuli(Y^(73/128)),
w = f*g. The genuinely missing analytic task is the displayed energy bound. -/
theorem signed_error_le_of_dispersion {Y a b c C : ℝ} (hY : 1 < Y)
    (hsum : a+b+c=1) (hC : 0 ≤ C) (D : Finset ℕ) (w : ℕ → ℂ)
    (hdisp : dispersionEnergy (TwinH2.boxPrimes (Y^a)) D w ⌊4*Y^(b+c)⌋₊ ≤
      C * Y^(1+a) / (Real.log Y)^60) :
    ‖∑ d ∈ D, w d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ≤
      4 * Real.sqrt C * Y / (Real.log Y)^30 := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos hY
  have hpower : Y^(1-a) * Y^(1+a) = Y^2 := by
    rw [← Real.rpow_add hY0, show (1-a)+(1+a) = (2:ℝ) by ring, Real.rpow_two]
  have hmajor : ‖∑ d ∈ D, w d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ^ 2 ≤
      (4 * Real.sqrt C * Y / (Real.log Y)^30)^2 := by
    calc
      _ ≤ 16 * Y^(1-a) *
          dispersionEnergy (TwinH2.boxPrimes (Y^a)) D w ⌊4*Y^(b+c)⌋₊ :=
        signed_error_sq_le_box_dispersion hY0 hsum D w
      _ ≤ 16 * Y^(1-a) * (C * Y^(1+a) / (Real.log Y)^60) :=
        mul_le_mul_of_nonneg_left hdisp (by positivity)
      _ = 16 * C * (Y^(1-a) * Y^(1+a)) / (Real.log Y)^60 := by ring
      _ = 16 * C * Y^2 / (Real.log Y)^60 := by rw [hpower]
      _ = (4 * Real.sqrt C * Y / (Real.log Y)^30)^2 := by
        simp only [div_pow, mul_pow, Real.sq_sqrt hC]
        ring
  exact le_of_sq_le_sq hmajor (by positivity)

#print axioms signed_error_sq_le_box_dispersion
#print axioms dispersionEnergy_expand
#print axioms signed_error_le_of_dispersion

end TwinH2.Linnik
