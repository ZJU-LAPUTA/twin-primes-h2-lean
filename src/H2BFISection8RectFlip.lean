import H2BFISection8Reciprocity
import H2BFISection8DMean

/-! Removing the smooth reciprocity factor over both sharp boxes,
with a harmonic cost down to c=d=1. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.MaynardW4
namespace TwinH2.BFISection8

def flippedRect (C D z : ℕ) (y : ℤ) : ℂ :=
  ∑ d ∈ Icc 1 D, ∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c

theorem rect_flip_error (C D z : ℕ) (y : ℤ) (hz : 0 < z) :
    ‖rect C D z y - flippedRect C D z y‖ ≤
      2*π*(y.natAbs : ℝ)/z*(1+Real.log C)*(1+Real.log D) := by
  let E := 2*π*(y.natAbs : ℝ)/z
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ (1+Real.log C) := (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (harmonic_prefix C)
  have hr : rect C D z y - flippedRect C D z y =
      ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, (phase c z y d-phase (d*z) 1 (-y) c) := by
    rw [rect,flippedRect,sum_comm (s:=Icc 1 D),← sum_sub_distrib]
    simp only [sum_sub_distrib]
  rw [hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, E*(c : ℝ)⁻¹*(d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      apply (phase_flip_error c d z y (mem_Icc.mp hc).1 (mem_Icc.mp hd).1 hz).trans_eq
      dsimp [E]; ring
    _ = E*(∑ c ∈ Icc 1 C, (c : ℝ)⁻¹)*(∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) := by
      simp_rw [← mul_sum]
      rw [← sum_mul,← mul_sum]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (harmonic_prefix C) hE)
      (harmonic_prefix D) (sum_nonneg (fun _ _ => by positivity)) (mul_nonneg hE hC)

#print axioms rect_flip_error
end TwinH2.BFISection8
