import H2LinnikDispersion

/-!
# Linnik dispersion retaining the common small modulus factor

The small factor q is outside the inner kernel. Cauchy--Schwarz acts on
(q,m), so expanding the resulting square retains a common q and independent
large factors r_1,r_2. This is the arrangement used by the IP method.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

/-- The modulus carrier D may be the full odd range or its high-modulus part. -/
def blockKernel (P D : Finset ℕ) (S : ℝ) (g : ℕ → ℂ) (q m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ r ∈ factorRange S,
    if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0

def blockDispersionEnergy (P D : Finset ℕ) (R S : ℝ) (g : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ q ∈ factorRange R, ∑ m ∈ Icc 1 M, ‖blockKernel P D S g q m‖ ^ 2

theorem blockDispersionEnergy_nonneg (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℕ) : 0 ≤ blockDispersionEnergy P D R S g M := by
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem convolution_subset_rectangle (Q R S : ℝ) (D : Finset ℕ)
    (hD : D ⊆ TwinH2.boxModuli Q) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) (E : ℕ → ℂ) :
    (∑ d ∈ D, (f*g) d * E d) =
      ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ D),
        (f t.1*g t.2) * E (t.1*t.2) := by
  calc
    _ = ∑ d ∈ D, (f*g) d * (if d ∈ D then E d else 0) := by
      apply sum_congr rfl
      intro d hd
      rw [if_pos hd]
    _ = ∑ d ∈ TwinH2.boxModuli Q, (f*g) d * (if d ∈ D then E d else 0) := by
      apply sum_subset hD
      intro d hd hnot
      simp only [if_neg hnot, mul_zero]
    _ = ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ TwinH2.boxModuli Q),
        (f t.1*g t.2) * (if t.1*t.2 ∈ D then E (t.1*t.2) else 0) :=
      convolution_rectangle Q R S hf hg _
    _ = _ := by
      rw [sum_filter, sum_filter]
      apply sum_congr rfl
      intro t ht
      by_cases h : t.1*t.2 ∈ D
      · simp only [h, if_true, hD h]
      · by_cases hh : t.1*t.2 ∈ TwinH2.boxModuli Q <;>
          simp only [h, if_false, hh, if_true, mul_zero]

/-- Exact decomposition before applying Cauchy in the common q coordinate. -/
theorem kernel_eq_sum_blocks (P D : Finset ℕ) (Q R S : ℝ)
    (hD : D ⊆ TwinH2.boxModuli Q) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) (m : ℕ) :
    kernel P D (fun d => (f*g) d) m =
      ∑ q ∈ factorRange R, f q * blockKernel P D S g q m := by
  unfold kernel blockKernel
  calc
    _ = ∑ n ∈ P, ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ D),
        (f t.1*g t.2) * (classDefect (t.1*t.2) 2 (m*n) : ℂ) := by
      apply sum_congr rfl
      intro n hn
      exact convolution_subset_rectangle Q R S D hD hf hg _
    _ = ∑ n ∈ P, ∑ q ∈ factorRange R, f q *
        ∑ r ∈ factorRange S, if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [sum_filter]
      unfold rectangle
      refine (sum_product' (factorRange R) (factorRange S)
        (fun q r => if q*r ∈ D then (f q*g r) *
          (classDefect (q*r) 2 (m*n) : ℂ) else 0)).trans ?_
      apply sum_congr rfl
      intro q hq
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      by_cases h : q*r ∈ D <;> simp [h, mul_assoc]
    _ = ∑ q ∈ factorRange R, ∑ n ∈ P, f q *
        ∑ r ∈ factorRange S, if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0 := sum_comm
    _ = _ := by simp only [mul_sum]

theorem signed_error_eq_blocks {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (Q R S : ℝ) (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    (∑ d ∈ D, (f*g) d * TwinH2.primeBoxDiscrepancy Y a b c d) =
      ∑ q ∈ factorRange R, f q *
        ∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
          blockKernel (TwinH2.boxPrimes (Y^a)) D S g q m := by
  rw [signed_error_eq_long_pair hY a b c M hM D (fun d => (f*g) d)]
  simp_rw [kernel_eq_sum_blocks _ _ Q R S hD hf hg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  ring

/-- The two Cauchy factors contain the small-modulus coefficient and the
long prime coefficient; the remaining square shares q on both sides. -/
theorem signed_error_sq_le_block_factors {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (Q R S : ℝ) (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ D, (f*g) d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ^ 2 ≤
      (∑ q ∈ factorRange R, ‖f q‖ ^ 2) *
        (∑ m ∈ Icc 1 M, ‖primePairCoefficient (Y^b) (Y^c) m‖ ^ 2) *
          blockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g M := by
  rw [signed_error_eq_blocks hY a b c M hM Q R S D hD hf hg]
  apply (norm_sum_mul_sq_le _ _ _).trans
  have hb :
      (∑ q ∈ factorRange R,
        ‖∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
          blockKernel (TwinH2.boxPrimes (Y^a)) D S g q m‖ ^ 2) ≤
        (∑ m ∈ Icc 1 M, ‖primePairCoefficient (Y^b) (Y^c) m‖ ^ 2) *
          blockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D R S g M := by
    unfold blockDispersionEnergy
    rw [mul_sum]
    exact sum_le_sum (fun q hq => norm_sum_mul_sq_le _ _ _)
  exact (mul_le_mul_of_nonneg_left hb (sum_nonneg (fun _ _ => sq_nonneg _))).trans_eq
    (mul_assoc _ _ _).symm

theorem factorRange_energy_le {R : ℝ} (hR : 0 ≤ R)
    {f : ArithmeticFunction ℂ} (hf : OrderOneAt R f) :
    (∑ q ∈ factorRange R, ‖f q‖ ^ 2) ≤ R := by
  calc
    _ ≤ ∑ _q ∈ factorRange R, (1 : ℝ) := by
      apply sum_le_sum
      intro q hq
      have h := hf.2 q
      have hn := norm_nonneg (f q)
      nlinarith
    _ = (⌊R⌋₊ : ℝ) := by simp [factorRange]
    _ ≤ R := Nat.floor_le hR

/-- For R=Y^(a-delta), the exact prefactor is at most 16 Y^(1-delta). -/
theorem signed_error_sq_le_ip_blocks {Y a b c delta : ℝ} (hY : 0 < Y)
    (hsum : a+b+c=1) (Q S : ℝ) (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt (Y^(a-delta)) f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ D, (f*g) d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ^ 2 ≤
      16 * Y^(1-delta) *
        blockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D (Y^(a-delta)) S g ⌊4*Y^(b+c)⌋₊ := by
  apply (signed_error_sq_le_block_factors hY a b c _ le_rfl Q _ S D hD hf hg).trans
  have hfE := factorRange_energy_le (Real.rpow_nonneg hY.le _) hf
  have hbE := long_prime_pair_energy hY hsum
  have hp : Y^(a-delta) * (16 * Y^(1-a)) = 16 * Y^(1-delta) := by
    calc
      _ = 16 * (Y^(a-delta) * Y^(1-a)) := by ring
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; congr 1; ring
  apply mul_le_mul_of_nonneg_right _ (blockDispersionEnergy_nonneg _ _ _ _ _ _)
  exact (mul_le_mul hfE hbE (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq hp

/-- The remaining analytic target after the correct common-q Cauchy step.
The displayed block-energy estimate is a hypothesis, not a proved bound. -/
theorem signed_error_le_of_ip_blocks {Y a b c delta C : ℝ} (hY : 1 < Y)
    (hsum : a+b+c=1) (hC : 0 ≤ C) (Q S : ℝ) (D : Finset ℕ)
    (hD : D ⊆ TwinH2.boxModuli Q) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt (Y^(a-delta)) f) (hg : OrderOneAt S g)
    (hblock : blockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D (Y^(a-delta)) S g
      ⌊4*Y^(b+c)⌋₊ ≤ C * Y^(1+delta) / (Real.log Y)^60) :
    ‖∑ d ∈ D, (f*g) d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ≤
      4 * Real.sqrt C * Y / (Real.log Y)^30 := by
  have hY0 : 0 < Y := by linarith
  have hpower : Y^(1-delta) * Y^(1+delta) = Y^2 := by
    rw [← Real.rpow_add hY0, show (1-delta)+(1+delta)=(2:ℝ) by ring, Real.rpow_two]
  have hmajor : ‖∑ d ∈ D, (f*g) d * TwinH2.primeBoxDiscrepancy Y a b c d‖ ^ 2 ≤
      (4 * Real.sqrt C * Y / (Real.log Y)^30)^2 := by
    calc
      _ ≤ 16 * Y^(1-delta) * blockDispersionEnergy (TwinH2.boxPrimes (Y^a)) D
          (Y^(a-delta)) S g ⌊4*Y^(b+c)⌋₊ := signed_error_sq_le_ip_blocks hY0 hsum Q S D hD hf hg
      _ ≤ 16 * Y^(1-delta) * (C * Y^(1+delta) / (Real.log Y)^60) :=
        mul_le_mul_of_nonneg_left hblock (by positivity)
      _ = 16 * C * (Y^(1-delta) * Y^(1+delta)) / (Real.log Y)^60 := by ring
      _ = 16 * C * Y^2 / (Real.log Y)^60 := by rw [hpower]
      _ = (4 * Real.sqrt C * Y / (Real.log Y)^30)^2 := by
        simp only [div_pow, mul_pow, Real.sq_sqrt hC]
        ring
  exact le_of_sq_le_sq hmajor (by positivity)

#print axioms signed_error_eq_blocks
#print axioms signed_error_sq_le_ip_blocks
#print axioms signed_error_le_of_ip_blocks

end TwinH2.Linnik
