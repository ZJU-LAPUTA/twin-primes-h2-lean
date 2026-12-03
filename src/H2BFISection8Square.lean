import H2BFISection8Definitions

/-! Exact expansion of the BFI supremum for arbitrary joint
coefficients alpha(h,j), with the modulus variable c still free. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.BFISection8

theorem joint_square (a : ℤ) (T : Finset Short) (α : ℕ → ℕ → ℂ) (c d k : ℕ) :
    ((‖∑ x ∈ T, α x.1 x.2*atom a c d k x‖^2 : ℝ) : ℂ) =
    ∑ x ∈ T, ∑ w ∈ T, coefficient α (k,x,w)*
      TwinH2.MaynardW4.phase c (indexZ (k,x,w)) (indexY a (k,x,w)) d := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [map_mul]
  simp only [coefficient,atom,indexZ,indexY]
  rw [← TwinH2.MaynardW4.phase_mul_conj]
  ring

theorem energy_eq_expanded (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ) :
    (energy a C D K H J α : ℂ) =
      ∑ i ∈ carrier K H J, coefficient α i*rect C D (indexZ i) (indexY a i) := by
  let G : ℕ → ℕ → Index → ℂ := fun c d i => coefficient α i *
    TwinH2.MaynardW4.phase c (indexZ i) (indexY a i) d
  have he (c d : ℕ) :
      ∑ k ∈ Icc 1 K, ((‖∑ x ∈ Icc 1 H ×ˢ Icc 1 J, α x.1 x.2 * atom a c d k x‖^2 : ℝ) : ℂ) =
      ∑ i ∈ carrier K H J, G c d i := by
    simp_rw [joint_square a (Icc 1 H ×ˢ Icc 1 J) α c d]
    simp only [carrier,sum_product,G]
  simp only [energy,Complex.ofReal_sum,he]
  calc
    _ = ∑ c ∈ Icc 1 C, ∑ i ∈ carrier K H J, ∑ d ∈ Icc 1 D, G c d i :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ carrier K H J, ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, G c d i := sum_comm
    _ = _ := by simp only [G,rect,mul_sum]

theorem rect_trivial (C D z : ℕ) (y : ℤ) : ‖rect C D z y‖ ≤ (C : ℝ)*D := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ Icc 1 C, ∑ _d ∈ Icc 1 D, (1 : ℝ) := by
      apply sum_le_sum
      intro c hc
      exact (norm_sum_le _ _).trans (sum_le_sum (fun d hd => TwinH2.MaynardW4.phase_norm_le ..))
    _ = _ := by simp

theorem joint_coefficient_norm (α : ℕ → ℕ → ℂ) (ha : ∀ h j, ‖α h j‖ ≤ 1) (i : Index) :
    ‖coefficient α i‖ ≤ 1 := by
  simp only [coefficient,norm_mul,Complex.norm_conj]
  simpa only [one_mul] using mul_le_mul (ha _ _) (ha _ _) (norm_nonneg _) zero_le_one

#print axioms joint_square
#print axioms energy_eq_expanded
#print axioms rect_trivial
#print axioms joint_coefficient_norm
end TwinH2.BFISection8
