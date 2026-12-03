import H2MaynardW4LongRow
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson

/-! The literal product of the fixed smooth majorants in the W4 rectangle.
Abel summation keeps every complete period in the b variable. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4

def smoothRow (B : ℝ) (c z : ℕ) (y : ℤ) : ℂ :=
  ∑ j ∈ range ⌊3*B⌋₊, (scaledDyadicCutoff B ((j : ℝ)+1) : ℂ)*phase c z y ((j : ℤ)+1)

def rectangle (B C : ℝ) (z : ℕ) (y : ℤ) : ℂ :=
  ∑ c ∈ Ioc 0 ⌊3*C⌋₊, (scaledDyadicCutoff C c : ℂ)*smoothRow B c z y

theorem cutoff_local_lipschitz :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ Set.Icc (0 : ℝ) 4, ∀ y ∈ Set.Icc (0 : ℝ) 4,
      |dyadicCutoff x-dyadicCutoff y| ≤ D*|x-y| := by
  have hd : Continuous (deriv dyadicCutoff) := dyadicCutoff_contDiff.continuous_deriv (by norm_num)
  obtain ⟨v,hv,hmax⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num)) hd.norm.continuousOn
  refine ⟨‖deriv dyadicCutoff v‖,norm_nonneg _,fun x hx y hy => ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 4).norm_image_sub_le_of_norm_deriv_le
      (fun w _ => dyadicCutoff_contDiff.differentiable (by norm_num) w)
      (fun w hw => hmax hw) hy hx

private theorem finite_abel (w v : ℕ → ℂ) (J : ℕ) :
    ∑ j ∈ range J, w j*v j =
      w J*(∑ j ∈ range J, v j) +
        ∑ i ∈ range J, (w i-w (i+1))*(∑ j ∈ range (i+1), v j) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ (fun i => w i*v i),ih,
      sum_range_succ (fun i => (w i-w (i+1))*(∑ j ∈ range (i+1), v j))]
    simp only [sum_range_succ v J]
    ring

theorem smoothRow_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℝ) (c z : ℕ) (y : ℤ), 1 ≤ B → 0 < c →
      ‖smoothRow B c z y‖ ≤ K*(1+3*B/(c : ℝ))*
        sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ) := by
  obtain ⟨A,hA,hr⟩ := long_row_norm hε
  obtain ⟨D,hD,hLip⟩ := cutoff_local_lipschitz
  refine ⟨(1+3*D)*A,by positivity,fun B c z y hB hc => ?_⟩
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have hc0 : 0 < (c : ℝ) := by exact_mod_cast hc
  let J := ⌊3*B⌋₊
  let v : ℕ → ℂ := fun j => phase c z y ((j : ℤ)+1)
  let w : ℕ → ℂ := fun j => (scaledDyadicCutoff B ((j : ℝ)+1) : ℂ)
  let V := (1+3*B/(c : ℝ))*(A*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hJ : (J : ℝ) ≤ 3*B := Nat.floor_le (by positivity)
  have hp (j : ℕ) (hj : j ≤ J) : ‖∑ k ∈ range j, v k‖ ≤ V := by
    rw [show (∑ k ∈ range j, v k) = shiftedReciprocalRow c z y 0 j from
      (row_eq_nat_prefix c z y j).symm]
    apply (hr c z y 0 j hc (Nat.cast_nonneg _)).trans
    simp only [sub_zero]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact add_le_add (le_refl 1) (div_le_div_of_nonneg_right
      ((by exact_mod_cast hj : (j : ℝ) ≤ J).trans hJ) hc0.le)
  have hw : ‖w J‖ ≤ 1 := by
    simpa only [w,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
      using scaledDyadicCutoff_le_one B ((J : ℝ)+1)
  have hd (i : ℕ) (hi : i < J) : ‖w i-w (i+1)‖ ≤ D/B := by
    have hi' : (i : ℝ)+1 ≤ J := by exact_mod_cast hi
    have h1 : ((i : ℝ)+1)/B ∈ Set.Icc (0 : ℝ) 4 := by
      exact ⟨by positivity,(div_le_iff₀ hB0).mpr (by linarith)⟩
    have h2 : ((i : ℝ)+2)/B ∈ Set.Icc (0 : ℝ) 4 := by
      exact ⟨by positivity,(div_le_iff₀ hB0).mpr (by linarith)⟩
    have hh := hLip _ h1 _ h2
    rw [show ((i : ℝ)+1)/B-((i : ℝ)+2)/B= -(1/B) by ring,
      abs_neg,abs_of_pos (by positivity : 0<1/B)] at hh
    simp only [w,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,scaledDyadicCutoff,
      Nat.cast_add,Nat.cast_one]
    simpa only [show (i : ℝ)+1+1=(i : ℝ)+2 by ring,mul_one_div] using hh
  change ‖∑ j ∈ range J, w j*v j‖ ≤ _
  rw [finite_abel]
  apply (norm_add_le _ _).trans
  calc
    _ ≤ 1*V + ∑ _i ∈ range J, (D/B)*V := by
      rw [norm_mul]
      apply add_le_add (mul_le_mul hw (hp J le_rfl) (norm_nonneg _) zero_le_one)
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      exact mul_le_mul (hd i (mem_range.mp hi)) (hp _ (mem_range.mp hi))
        (norm_nonneg _) (by positivity)
    _ = V+((J : ℝ)/B)*D*V := by simp; ring
    _ ≤ V+3*D*V := by
      apply add_le_add (le_refl V)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ hB0).mpr hJ) hD) hV
    _ = _ := by dsimp [V]; ring

theorem smooth_rectangle_weil {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B C : ℝ) (z : ℕ) (y : ℤ), 1 ≤ B → 0 < C → y ≠ 0 →
      ‖rectangle B C z y‖ ≤ K*(C+6*B)*(3*C)^(1/2+ε : ℝ)*y.natAbs.divisors.card := by
  obtain ⟨A,hA,hr⟩ := smoothRow_norm hε
  refine ⟨3*A,by positivity,fun B C z y hB hC hy => ?_⟩
  have hB0 := zero_lt_one.trans_le hB
  let U := A*(1+6*B/C)*(3*C)^(1/2+ε : ℝ)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c ∈ Ioc 0 ⌊3*C⌋₊, U*(c.gcd y.natAbs : ℝ) := by
      apply sum_le_sum
      intro c hc
      have hc0 : 0 < c := (mem_Ioc.mp hc).1
      have hc' : 0 < (c : ℝ) := by exact_mod_cast hc0
      by_cases hz : scaledDyadicCutoff C c = 0
      · simp only [hz,Complex.ofReal_zero,zero_mul,norm_zero]
        positivity
      have hcut := scaledDyadicCutoff_mem_Icc_of_ne_zero hC hz
      have hscale : 3*B/(c : ℝ) ≤ 6*B/C := by
        apply (div_le_div_of_nonneg_left (by positivity : 0≤3*B) (by linarith : 0<C/2) hcut.1).trans_eq
        field_simp
        ring
      rw [norm_mul]
      have hw : ‖(scaledDyadicCutoff C c : ℂ)‖ ≤ 1 := by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (scaledDyadicCutoff_nonneg _ _)]
          using scaledDyadicCutoff_le_one C c
      apply (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      rw [one_mul]
      apply (hr B c z y hB hc0).trans
      calc
        _ ≤ A*(1+6*B/C)*(c.gcd y.natAbs : ℝ)*(3*C)^(1/2+ε : ℝ) := by
          exact mul_le_mul (mul_le_mul
            (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) hscale) hA.le)
            (sqrt_nat_le_self _) (Real.sqrt_nonneg _) (by positivity))
            (Real.rpow_le_rpow hc'.le hcut.2 (by linarith)) (Real.rpow_nonneg hc'.le _)
            (by positivity)
        _ = _ := by dsimp [U]; ring
    _ = U * ∑ c ∈ Ioc 0 ⌊3*C⌋₊, (c.gcd y.natAbs : ℝ) := (mul_sum _ _ _).symm
    _ ≤ U*((⌊3*C⌋₊ : ℝ)*y.natAbs.divisors.card) :=
      mul_le_mul_of_nonneg_left (gcd_mean_Ioc (Int.natAbs_ne_zero.mpr hy) _) hU
    _ ≤ U*((3*C)*y.natAbs.divisors.card) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)) hU
    _ = _ := by dsimp [U]; field_simp

#print axioms cutoff_local_lipschitz
#print axioms smoothRow_norm
#print axioms smooth_rectangle_weil
end TwinH2.MaynardW4
