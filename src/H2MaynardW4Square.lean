import H2MaynardW4Phase
import H2MaynardW4Smooth

/-! Maynard II §8's nonnegative W4 before expanding its square. The
same bounded complex coefficient occurs with its conjugate on expansion. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.MaynardW4

def smoothBox (B C : ℝ) : Finset (ℕ × ℕ) := (Ioc 0 ⌊3*C⌋₊) ×ˢ (range ⌊3*B⌋₊)
def boxWeight (B C : ℝ) (x : ℕ × ℕ) : ℝ :=
  scaledDyadicCutoff C x.1*scaledDyadicCutoff B ((x.2 : ℝ)+1)
def w4 (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) (B C : ℝ) : ℝ :=
  ∑ x ∈ smoothBox B C, boxWeight B C x *
    ∑ f ∈ F, (square a f ((x.2 : ℤ)+1) x.1 S H w).re

theorem rectangle_eq_box (B C : ℝ) (z : ℕ) (y : ℤ) :
    rectangle B C z y = ∑ x ∈ smoothBox B C,
      (boxWeight B C x : ℂ)*phase x.1 z y ((x.2 : ℤ)+1) := by
  simp only [rectangle,smoothRow,smoothBox,boxWeight,sum_product,mul_sum,Complex.ofReal_mul,mul_assoc]

theorem w4_nonneg (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) (B C : ℝ) : 0 ≤ w4 a F S H w B C := by
  apply sum_nonneg
  intro x hx
  apply mul_nonneg (mul_nonneg (scaledDyadicCutoff_nonneg _ _) (scaledDyadicCutoff_nonneg _ _))
  apply sum_nonneg
  intro f hf
  simp only [square,Complex.ofReal_re]
  positivity

theorem w4_eq_expanded (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) (B C : ℝ) :
    (w4 a F S H w B C : ℂ)=expandedSum a (carrier F S H) w (rectangle B C) := by
  let T := carrier F S H
  let X := smoothBox B C
  let G : (ℕ × ℕ) → Tuple → ℂ := fun x i =>
    phase x.1 (signedIndex a i).1 (signedIndex a i).2 ((x.2 : ℤ)+1)
  have he (x : ℕ × ℕ) : ∑ f ∈ F, ((square a f ((x.2 : ℤ)+1) x.1 S H w).re : ℂ) =
      ∑ i ∈ T, coefficient w i*G x i := by
    have hr (f : ℤ) : ((square a f ((x.2 : ℤ)+1) x.1 S H w).re : ℂ) =
        square a f ((x.2 : ℤ)+1) x.1 S H w := by rfl
    simp_rw [hr]
    simp only [square_expand,T,carrier,sum_product,G]
  rw [w4,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,he]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [rectangle_eq_box,mul_sum]
  apply sum_congr rfl
  intro x hx
  dsimp only [G]
  ring

#print axioms rectangle_eq_box
#print axioms w4_nonneg
#print axioms w4_eq_expanded
end TwinH2.MaynardW4
