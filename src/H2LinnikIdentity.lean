import H2LongPair
import TwinH2FixedSplit

/-!
# Exact Linnik regrouping of the H2 discrepancy

The short variable remains a literal prime. The coefficient of the long
variable counts the two long prime boxes, with their full ordered multiplicity.
Both the congruence term and the coprime main term are retained exactly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

/-- The signed short-prime/modulus kernel, before any triangle inequality. -/
def kernel (P D : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ d ∈ D, w d * (classDefect d 2 (m*n) : ℂ)

def residueKernel (P D : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ d ∈ D, if m*n % d = 2 % d then w d else 0

def coprimeKernel (P D : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ d ∈ D, if (m*n).Coprime d then w d / (d.totient : ℂ) else 0

/-- The exact main term still contains gcd(m*n,d)=1. -/
theorem kernel_eq_residue_sub_coprime (P D : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) :
    kernel P D w m = residueKernel P D w m - coprimeKernel P D w m := by
  unfold kernel residueKernel coprimeKernel
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  unfold classDefect
  split_ifs <;> push_cast <;> ring

theorem classDefect_complex (d z : ℕ) :
    (classDefect d 2 z : ℂ) =
      (if z % d = 2 % d then (1 : ℂ) else 0) -
        (if z.Coprime d then (1 : ℂ) else 0) / (d.totient : ℂ) := by
  unfold classDefect
  split_ifs <;> push_cast <;> ring

/-- Exact centering, with no primality-density approximation. -/
theorem boxDiscrepancy_eq_classDefect_sum (Y a b c : ℝ) (d : ℕ) :
    TwinH2.primeBoxDiscrepancy Y a b c d =
      ∑ t ∈ TwinH2.boxTriples Y a b c,
        (classDefect d 2 (TwinH2.tripleProduct t) : ℂ) := by
  simp only [classDefect_complex, sum_sub_distrib, ← sum_div, sum_boole]
  rfl

/-- A value sum over the actual long coefficient is exactly the original
ordered three-prime sum; the first prime remains the short variable. -/
theorem long_pair_times_short_sum {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M) (F : ℕ → ℂ) :
    (∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
      ∑ n ∈ TwinH2.boxPrimes (Y^a), F (m*n)) =
      ∑ t ∈ TwinH2.boxTriples Y a b c, F (TwinH2.tripleProduct t) := by
  have hM' : ⌊4*(Y^b)*(Y^c)⌋₊ ≤ M := by
    rw [mul_assoc, ← Real.rpow_add hY]
    exact hM
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ TwinH2.boxPrimes (Y^a),
        primePairCoefficient (Y^b) (Y^c) m * F (m*n) := by simp only [mul_sum]
    _ = ∑ n ∈ TwinH2.boxPrimes (Y^a), ∑ m ∈ Icc 1 M,
        primePairCoefficient (Y^b) (Y^c) m * F (m*n) := sum_comm
    _ = ∑ n ∈ TwinH2.boxPrimes (Y^a), ∑ p ∈ TwinH2.boxPrimes (Y^b),
        ∑ q ∈ TwinH2.boxPrimes (Y^c), F (p*q*n) := by
      apply sum_congr rfl
      intro n hn
      exact primePairCoefficient_sum (Real.rpow_nonneg hY.le _)
        (Real.rpow_nonneg hY.le _) M hM' _
    _ = _ := by
      symm
      unfold TwinH2.boxTriples TwinH2.tripleProduct
      refine (sum_product' (TwinH2.boxPrimes (Y^a))
        ((TwinH2.boxPrimes (Y^b)).product (TwinH2.boxPrimes (Y^c)))
        (fun n pq => F (n*pq.1*pq.2))).trans ?_
      apply sum_congr rfl
      intro n hn
      refine (sum_product' (TwinH2.boxPrimes (Y^b)) (TwinH2.boxPrimes (Y^c))
        (fun p q => F (n*p*q))).trans ?_
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      congr 1
      ring

/-- The Linnik rearrangement: the entire signed discrepancy is paired with
one common long coefficient, which can now be removed by Cauchy--Schwarz. -/
theorem signed_error_eq_long_pair {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (D : Finset ℕ) (w : ℕ → ℂ) :
    (∑ d ∈ D, w d * TwinH2.primeBoxDiscrepancy Y a b c d) =
      ∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
        kernel (TwinH2.boxPrimes (Y^a)) D w m := by
  calc
    _ = ∑ d ∈ D, ∑ t ∈ TwinH2.boxTriples Y a b c,
        w d * (classDefect d 2 (TwinH2.tripleProduct t) : ℂ) := by
      simp only [boxDiscrepancy_eq_classDefect_sum, mul_sum]
    _ = ∑ t ∈ TwinH2.boxTriples Y a b c,
        ∑ d ∈ D, w d * (classDefect d 2 (TwinH2.tripleProduct t) : ℂ) := sum_comm
    _ = _ := by
      simpa only [kernel] using
        (long_pair_times_short_sum hY a b c M hM
          (fun z => ∑ d ∈ D, w d * (classDefect d 2 z : ℂ))).symm

/-- Modulus factorization remains inside the kernel. Repeated factorizations,
complex signs, and the odd-modulus carrier are all retained. -/
theorem kernel_convolution_rectangle (P : Finset ℕ) (Q R S : ℝ)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) (m : ℕ) :
    kernel P (TwinH2.boxModuli Q) (fun d => (f*g) d) m =
      ∑ n ∈ P, ∑ t ∈ (rectangle R S).filter
        (fun t => t.1*t.2 ∈ TwinH2.boxModuli Q),
        (f t.1 * g t.2) * (classDefect (t.1*t.2) 2 (m*n) : ℂ) := by
  unfold kernel
  apply sum_congr rfl
  intro n hn
  exact convolution_rectangle Q R S hf hg _

#print axioms kernel_eq_residue_sub_coprime
#print axioms boxDiscrepancy_eq_classDefect_sum
#print axioms signed_error_eq_long_pair
#print axioms kernel_convolution_rectangle

end TwinH2.Linnik
