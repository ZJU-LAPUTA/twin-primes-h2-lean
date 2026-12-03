import H2BFISeparatedSum
import H2SplitBFIOuter

/-! The common Fourier coefficient and the outer row weight on a fixed full-gcd class. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open TwinH2.BFISection8

namespace TwinH2.Linnik

/-- Q denotes the upper end of the original small-axis block. -/
def bfiColumnAlpha (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (U : Finset ℕ) (sign : ℤ)
    (ξ : ℝ) (h j : ℕ) : ℂ :=
  if j ∈ U ∧ j.Coprime 2 then
    separatedAlpha f t (Q/(2*(t : ℝ))) ξ (sign*(h : ℤ)) j else 0

def bfiOuterParity (t : ℕ) (x : ShiftRow) : Prop :=
  x.r.Coprime 2 ∧ t.Coprime 2 ∧ x.s.Coprime 2

/-- The original common modulus and the conjugate second-column weight. -/
def bfiOuterWeight (f : ℕ → ℂ) (t : ℕ) (μ ξ : ℝ) (x : ShiftRow) : ℂ :=
  if bfiOuterParity t x then
    (x.r : ℂ)*star (f (t*x.s))*separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ
  else 0

theorem bfiColumnAlpha_norm_le_one (f : ℕ → ℂ) {t : ℕ} (ht : 0<t) {Q : ℝ} (hQ : 0<Q)
    (U : Finset ℕ) (hU : ∀ j ∈ U, Q/(2*(t : ℝ))≤j ∧ ‖f (t*j)‖≤1)
    (sign : ℤ) (ξ : ℝ) (h j : ℕ) : ‖bfiColumnAlpha f t Q U sign ξ h j‖≤1 := by
  by_cases hu : j ∈ U ∧ j.Coprime 2
  · rw [bfiColumnAlpha,if_pos hu]
    exact separatedAlpha_norm_le_one f t (by positivity) ξ _ j (hU j hu.1).1 (hU j hu.1).2
  · simp only [bfiColumnAlpha,if_neg hu,norm_zero,zero_le_one]

theorem bfiOuterWeight_norm_le (f : ℕ → ℂ) (t : ℕ) (μ ξ : ℝ) (x : ShiftRow)
    (hf : ‖f (t*x.s)‖≤1) : ‖bfiOuterWeight f t μ ξ x‖≤(x.r : ℝ) := by
  by_cases hp : bfiOuterParity t x
  · rw [bfiOuterWeight,if_pos hp,norm_mul,norm_mul,norm_star,Complex.norm_natCast]
    calc
      _ ≤ ((x.r : ℝ)*1)*1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)) (norm_separatedCutoff_le _ _ _ _)
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp [bfiOuterWeight,hp]

theorem bfiColumnAlpha_continuous (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (U : Finset ℕ)
    (sign : ℤ) (h j : ℕ) : Continuous (fun ξ : ℝ => bfiColumnAlpha f t Q U sign ξ h j) := by
  by_cases hu : j ∈ U ∧ j.Coprime 2
  · simp only [bfiColumnAlpha,if_pos hu,separatedAlpha,fourier_coe_apply]
    fun_prop
  · simp only [bfiColumnAlpha,if_neg hu]
    exact continuous_const

theorem bfiOuterWeight_continuous (f : ℕ → ℂ) (t : ℕ) (μ : ℝ) (x : ShiftRow) :
    Continuous (fun ξ : ℝ => bfiOuterWeight f t μ ξ x) := by
  by_cases hp : bfiOuterParity t x
  · simp only [bfiOuterWeight,if_pos hp]
    exact continuous_const.mul (separatedCutoff_continuous _ _ _)
  · simp only [bfiOuterWeight,if_neg hp]
    exact continuous_const

theorem bfi_signed_row_continuous (A : ℤ) (H J : ℕ) (f : ℕ → ℂ) (t : ℕ) (Q : ℝ)
    (U : Finset ℕ) (sign : ℤ) (x : ShiftRow) :
    Continuous (fun ξ : ℝ => bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k) := by
  unfold bfiRowValue
  exact continuous_finsetSum _ (fun y _ =>
    (bfiColumnAlpha_continuous f t Q U sign y.1 y.2).mul continuous_const)

/-- Both physical smooth scales M and 2M lie in this common interval. -/
theorem bfiOuterCutoff_common_support {M μ R Q : ℝ} (hM : 4≤M) (hμ : M≤μ) (hμ' : μ≤2*M)
    (hR : 0<R) (hQ : 0<Q) (t : ℕ) (x : ShiftRow) (hp : 0<x.p)
    (hr : R≤(x.r : ℝ)) (hs : Q/2≤((t*x.s : ℕ) : ℝ)) :
    tsupport (separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ))) ⊆
      Set.Icc 0 (10*M/(R*Q)) := by
  have hRQ : 0<R*Q := mul_pos hR hQ
  have hprod : R*Q/2≤(x.r : ℝ)*((t*x.s : ℕ) : ℝ) := by
    calc
      _ = R*(Q/2) := by ring
      _ ≤ _ := mul_le_mul hr hs (by positivity) (Nat.cast_nonneg _)
  have hz := separatedCutoff_CRT_common_support (r := x.r) (Nat.dvd_mul_right t x.s)
    hp (show 0<R*Q/2 by positivity) hprod (hM.trans hμ)
  intro ξ hξ
  obtain ⟨hl,hu⟩ := hz hξ
  refine ⟨hl,hu.trans ?_⟩
  rw [show (5*μ/2)/(R*Q/2)=(5*μ)/(R*Q) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hRQ.le

#print axioms bfiColumnAlpha_norm_le_one
#print axioms bfiOuterWeight_norm_le
#print axioms bfi_signed_row_continuous
#print axioms bfiOuterCutoff_common_support

end TwinH2.Linnik

