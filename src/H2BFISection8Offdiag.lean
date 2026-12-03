import H2BFISection8Rows
import H2BFISection8RectFlip
import H2BFISection8Diagonal
import H2BFISection8ArchSum

/-! Collect the genuine nonzero numerators, including the complete
two free axes and every joint coefficient. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8

def plusMoment (a : ℤ) (K H J : ℕ) : ℝ :=
  ∑ i ∈ carrier K H J, √((indexZ i).gcd (indexY a i).natAbs : ℝ)*√(indexZ i : ℝ)

def minusMoment (a : ℤ) (K H J : ℕ) : ℝ :=
  ∑ i ∈ carrier K H J, √((indexZ i).gcd (indexY a i).natAbs : ℝ)/√(indexZ i : ℝ)

theorem off_diagonal_finite {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      0 < C → 0 < D → (∀ h j, ‖α h j‖ ≤ 1) →
      ‖∑ i ∈ offDiagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
        A*((D : ℝ)*(J : ℝ)^2)^ε*((a.natAbs : ℝ)*K*(2*H*J))^ε*(1+Real.log D)*
        (((D : ℝ)*√(D : ℝ))*plusMoment a K H J + ((C : ℝ)*√(D : ℝ))*minusMoment a K H J) +
        (2*π*(1+Real.log C)*(1+Real.log D))*
          (2*a.natAbs*(K : ℝ)^2*(H : ℝ)^3*J*(1+Real.log J)) := by
  obtain ⟨A,hA,hr⟩ := completed_rows hε
  obtain ⟨B,hB,hdiv⟩ := TwinH2.MaynardW4.divisor_pointwise hε
  refine ⟨A*B,mul_pos hA hB,fun a C D K H J α hC hD hw => ?_⟩
  let W := (A*B)*((D : ℝ)*(J : ℝ)^2)^ε*((a.natAbs : ℝ)*K*(2*H*J))^ε*(1+Real.log D)
  let L := 2*π*(1+Real.log C)*(1+Real.log D)
  let p (i : Index) := √((indexZ i).gcd (indexY a i).natAbs : ℝ)*√(indexZ i : ℝ)
  let m (i : Index) := √((indexZ i).gcd (indexY a i).natAbs : ℝ)/√(indexZ i : ℝ)
  let e (i : Index) := ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ)
  let Dp := (D : ℝ)*√(D : ℝ)
  let Cp := (C : ℝ)*√(D : ℝ)
  have hlD := Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)
  have hlC := Real.log_nonneg (show (1 : ℝ) ≤ C by exact_mod_cast hC)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hi (i : Index) (hi : i ∈ offDiagonal a K H J) :
      ‖coefficient α i * rect C D (indexZ i) (indexY a i)‖ ≤ W*(Dp*p i + Cp*m i) + L*e i := by
    have hmem := (mem_filter.mp hi).1
    have hy := (mem_filter.mp hi).2
    obtain ⟨hz,hzm,hym⟩ := index_bounds a hmem
    have hp1 : ((D : ℝ)*(indexZ i : ℝ))^ε ≤ ((D : ℝ)*J^2)^ε :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hzm) (Nat.cast_nonneg _)) hε.le
    have hp2 : ((indexY a i).natAbs.divisors.card : ℝ) ≤ B*((a.natAbs : ℝ)*K*(2*H*J))^ε := by
      apply (hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy))).trans
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hym) hε.le) hB.le
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (joint_coefficient_norm α hw i) (norm_nonneg _)).trans
    rw [one_mul]
    have htri : ‖rect C D (indexZ i) (indexY a i)‖ ≤
        ‖flippedRect C D (indexZ i) (indexY a i)‖+
        ‖rect C D (indexZ i) (indexY a i)-flippedRect C D (indexZ i) (indexY a i)‖ := by
      simpa only [add_sub_cancel] using norm_add_le (flippedRect C D (indexZ i) (indexY a i))
        (rect C D (indexZ i) (indexY a i)-flippedRect C D (indexZ i) (indexY a i))
    apply htri.trans (add_le_add _ _)
    · apply (hr C D (indexZ i) (indexY a i) hD hz hy).trans
      calc
        _ ≤ A*((D : ℝ)*J^2)^ε*√((indexZ i).gcd (indexY a i).natAbs : ℝ)*
          (B*((a.natAbs : ℝ)*K*(2*H*J))^ε)*(1+Real.log D)*
          (Dp*√(indexZ i : ℝ)+Cp/√(indexZ i : ℝ)) := by dsimp [Dp,Cp]; gcongr
        _ = _ := by dsimp [W,p,m]; ring
    · apply (rect_flip_error C D (indexZ i) (indexY a i) hz).trans_eq
      dsimp [L,e]; ring
  apply (norm_sum_le _ _).trans ((sum_le_sum hi).trans _)
  calc
    _ ≤ ∑ i ∈ carrier K H J, (W*(Dp*p i+Cp*m i)+L*e i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      dsimp [Dp,Cp,p,m,e]
      positivity
    _ = W*(Dp*plusMoment a K H J + Cp*minusMoment a K H J)+
        L*(∑ i ∈ carrier K H J, e i) := by
      simp only [sum_add_distrib,← mul_sum,plusMoment,minusMoment,p,m]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (arch_mass a K H J) hL)

#print axioms off_diagonal_finite
end TwinH2.BFISection8
