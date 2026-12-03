import H2LinnikBlocks

/-!
# The exact centered correlation after the common-q Cauchy step

This finite identity exposes the two independent large modulus factors and
short primes while retaining one common q and the complete coprime main terms.
It is the input shape for the subsequent CRT / Poisson analysis, not a bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

def blockAtom (D : Finset ℕ) (g : ℕ → ℂ) (q m : ℕ) (t : ℕ×ℕ) : ℂ :=
  if q*t.2 ∈ D then g t.2 * (classDefect (q*t.2) 2 (m*t.1) : ℂ) else 0

def centeredCorrelation (d₁ d₂ n₁ n₂ M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, classDefect d₁ 2 (m*n₁) * classDefect d₂ 2 (m*n₂)

theorem blockKernel_eq_sum_atoms (P D : Finset ℕ) (S : ℝ)
    (g : ℕ → ℂ) (q m : ℕ) :
    blockKernel P D S g q m =
      ∑ t ∈ P.product (factorRange S), blockAtom D g q m t := by
  unfold blockKernel blockAtom
  exact (sum_product' P (factorRange S) (fun n r =>
    if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0)).symm

theorem norm_sum_sq_cast {ι : Type*} (T : Finset ι) (F : ι → ℂ) :
    ((‖∑ t ∈ T, F t‖ ^ 2 : ℝ) : ℂ) =
      ∑ t₁ ∈ T, ∑ t₂ ∈ T, F t₁ * conj (F t₂) := by
  calc
    _ = (∑ t ∈ T, F t) * conj (∑ t ∈ T, F t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = _ := by
      rw [map_sum, sum_mul]
      simp only [mul_sum]

theorem atom_correlation_sum (D : Finset ℕ) (g : ℕ → ℂ)
    (q M : ℕ) (t₁ t₂ : ℕ×ℕ) :
    (∑ m ∈ Icc 1 M, blockAtom D g q m t₁ * conj (blockAtom D g q m t₂)) =
      if q*t₁.2 ∈ D ∧ q*t₂.2 ∈ D then
        (g t₁.2 * conj (g t₂.2)) *
          (centeredCorrelation (q*t₁.2) (q*t₂.2) t₁.1 t₂.1 M : ℂ)
      else 0 := by
  by_cases h₁ : q*t₁.2 ∈ D <;> by_cases h₂ : q*t₂.2 ∈ D
  · simp only [blockAtom, h₁, h₂, if_true, and_self,
      map_mul, Complex.conj_ofReal, centeredCorrelation, Complex.ofReal_sum, Complex.ofReal_mul,
      mul_sum]
    apply sum_congr rfl
    intro m hm
    ring
  · simp [blockAtom, h₁, h₂]
  · simp [blockAtom, h₁, h₂]
  · simp [blockAtom, h₁, h₂]

/-- Fixed common q, before any estimate on the centered m-correlation. -/
theorem block_square_sum_eq_correlations (P D : Finset ℕ) (S : ℝ)
    (g : ℕ → ℂ) (q M : ℕ) :
    ((∑ m ∈ Icc 1 M, ‖blockKernel P D S g q m‖ ^ 2 : ℝ) : ℂ) =
      ∑ t₁ ∈ P.product (factorRange S), ∑ t₂ ∈ P.product (factorRange S),
        if q*t₁.2 ∈ D ∧ q*t₂.2 ∈ D then
          (g t₁.2 * conj (g t₂.2)) *
            (centeredCorrelation (q*t₁.2) (q*t₂.2) t₁.1 t₂.1 M : ℂ)
        else 0 := by
  rw [Complex.ofReal_sum]
  simp only [blockKernel_eq_sum_atoms, norm_sum_sq_cast]
  rw [sum_comm]
  apply sum_congr rfl
  intro t₁ ht₁
  rw [sum_comm]
  apply sum_congr rfl
  intro t₂ ht₂
  exact atom_correlation_sum D g q M t₁ t₂

/-- Exact full dispersion expansion: q is shared, r_1,r_2 and n_1,n_2 are
independent, and complex g is paired with its complex conjugate. -/
theorem blockDispersionEnergy_eq_correlations (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℕ) :
    blockDispersionEnergy P D R S g M =
      (∑ q ∈ factorRange R,
        ∑ t₁ ∈ P.product (factorRange S), ∑ t₂ ∈ P.product (factorRange S),
          if q*t₁.2 ∈ D ∧ q*t₂.2 ∈ D then
            (g t₁.2 * conj (g t₂.2)) *
              (centeredCorrelation (q*t₁.2) (q*t₂.2) t₁.1 t₂.1 M : ℂ)
          else 0).re := by
  have hc : (blockDispersionEnergy P D R S g M : ℂ) =
      ∑ q ∈ factorRange R,
        ∑ t₁ ∈ P.product (factorRange S), ∑ t₂ ∈ P.product (factorRange S),
          if q*t₁.2 ∈ D ∧ q*t₂.2 ∈ D then
            (g t₁.2 * conj (g t₂.2)) *
              (centeredCorrelation (q*t₁.2) (q*t₂.2) t₁.1 t₂.1 M : ℂ)
          else 0 := by
    unfold blockDispersionEnergy
    rw [Complex.ofReal_sum]
    exact sum_congr rfl (fun q hq => block_square_sum_eq_correlations P D S g q M)
  simpa only [Complex.ofReal_re] using congrArg Complex.re hc

#print axioms atom_correlation_sum
#print axioms blockDispersionEnergy_eq_correlations

end TwinH2.Linnik
