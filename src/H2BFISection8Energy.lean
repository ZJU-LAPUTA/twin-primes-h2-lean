import H2BFISection8Offdiag
import H2BFISection8Envelope
import H2SplitMassBFIAverage

/-! Uniform four-term estimate for the BFI (8.2) finite square,
combining the real two-denominator determinant averages with the
reverse-completed rectangular rows. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8

def fourTerms (C D K H J : ℝ) : ℝ :=
  C*D*K*H*J+K*H^2*(D*√D)*J^3+K*H^2*(C*√D)*J+K^2*H^3*J

theorem energy_four_term_bound (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U : ℝ), 2 ≤ U → ∀ (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      0 < C → 0 < D → 0 < K → 0 < H → 0 < J → (C : ℝ) ≤ U → (D : ℝ) ≤ U →
      (K : ℝ) ≤ U → (H : ℝ) ≤ U → (J : ℝ) ≤ U → (∀ h j, ‖α h j‖ ≤ 1) →
      energy a C D K H J α ≤ A*U^ε*fourTerms C D K H J := by
  obtain ⟨δ,hδ,E,hE,hloss⟩ := common_loss a hε
  obtain ⟨A,hA,hdiag⟩ := diagonal_sum hδ
  obtain ⟨B,hB,hoff⟩ := off_diagonal_finite hδ
  obtain ⟨F,hF,hmean⟩ := gcd_weighted_means a ha hδ
  let V := A+B*F+4*π*a.natAbs
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨V*E,mul_pos hV hE,fun U hU C D K H J α hC hD hK hH hJ cU dU kU hU' jU hw => ?_⟩
  obtain ⟨l1,l2,l3⟩ := hloss U hU C D K H J hC hD hJ cU dU kU hU' jU
  obtain ⟨hp,hm⟩ := hmean K H J hK hH hJ
  let X1 := (C : ℝ)*D*K*H*J
  let X2 := (K : ℝ)*(H : ℝ)^2*(D*√(D : ℝ))*(J : ℝ)^3+
    (K : ℝ)*(H : ℝ)^2*(C*√(D : ℝ))*J
  let X3 := (K : ℝ)^2*(H : ℝ)^3*J
  let W := E*U^ε
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have x1 : 0 ≤ X1 := by dsimp [X1]; positivity
  have x2 : 0 ≤ X2 := by dsimp [X2]; positivity
  have x3 : 0 ≤ X3 := by dsimp [X3]; positivity
  have hlD := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
  have hmon : (D*√(D : ℝ))*plusMoment a K H J+(C*√(D : ℝ))*minusMoment a K H J ≤
      F*(2+(K : ℝ)*H*J)^δ*X2 := by
    apply (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
      (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
    dsimp [X2]; ring
  have hd' : ‖∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤ A*W*X1 := by
    apply (hdiag a C D K H J α ha hw).trans
    calc
      _ = A*((H : ℝ)*J)^δ*X1 := by dsimp [X1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l1 hA.le) x1
  have ho' : ‖∑ i ∈ offDiagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
      B*F*W*X2 + (4*π*a.natAbs)*W*X3 := by
    apply (hoff a C D K H J α hC hD hw).trans
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left hmon (by positivity)).trans
      calc
        _ = (B*F)*(((D : ℝ)*(J : ℝ)^2)^δ*((a.natAbs : ℝ)*K*(2*H*J))^δ*
            (2+(K : ℝ)*H*J)^δ*(1+log D))*X2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left l2 (mul_nonneg hB.le hF.le)) x2
    · calc
        _ = (4*π*a.natAbs)*((1+log C)*(1+log D)*(1+log J))*X3 := by dsimp [X3]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l3 (by positivity)) x3
  have he0 : 0 ≤ energy a C D K H J α :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he : (energy a C D K H J α : ℂ) =
      (∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i))+
      (∑ i ∈ offDiagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)) := by
    rw [energy_eq_expanded]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have eb := (norm_add_le _ _).trans (add_le_add hd' ho')
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he0] at eb
  apply eb.trans
  have hv1 : A ≤ V := by dsimp [V]; linarith [mul_nonneg hB.le hF.le,
    show 0 ≤ 4*π*(a.natAbs : ℝ) by positivity]
  have hv2 : B*F ≤ V := by dsimp [V]; linarith [show 0 ≤ 4*π*(a.natAbs : ℝ) by positivity]
  have hv3 : 4*π*(a.natAbs : ℝ) ≤ V := by dsimp [V]; linarith [mul_nonneg hB.le hF.le]
  apply (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv1 hW) x1)
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv2 hW) x2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv3 hW) x3))).trans_eq
  dsimp [X1,X2,X3,W,fourTerms]; ring

#print axioms energy_four_term_bound
end TwinH2.BFISection8
