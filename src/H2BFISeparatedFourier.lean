import H2SplitDistribution

/-! Exact affine Fourier separation of the dyadic Poisson amplitude and its small CRT phase. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

private theorem integral_affine_div (g : ℝ → ℂ) {D M : ℝ} (hD : 0<D) (hM : 0<M)
    (T : ℝ) :
    (∫ ξ : ℝ, g ((D*ξ+T)/M)) = (M/D) • ∫ x : ℝ, g x := by
  have harg (ξ : ℝ) : (D*ξ+T)/M = (ξ+T/D)/(M/D) := by
    field_simp
  calc
    _ = ∫ ξ : ℝ, g ((ξ+T/D)/(M/D)) := by simp only [harg]
    _ = ∫ ξ : ℝ, g (ξ/(M/D)) := integral_add_right_eq_self (fun x : ℝ => g (x/(M/D))) _
    _ = _ := by simpa only [abs_of_pos (div_pos hM hD)] using
                  Measure.integral_comp_div g (M/D)

/-- Both the original Schwartz amplitude and the positive small phase are absorbed
into one translated cutoff. The character left in the integrand has negative sign. -/
theorem dyadicFourier_smallPhase_separated {D j M : ℝ} (hD : 0<D) (hj : 0<j)
    (hM : 0<M) (T : ℝ) (h : ℤ) :
    (M/(D*j)) • (𝓕 dyadicCutoffSchwartz) ((M/(D*j))*(h : ℝ)) *
      fourier h ((T/(D*j) : ℝ) : UnitAddCircle) =
    (1/j : ℝ) • ∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
  let E (x : ℝ) := Real.fourierChar (-(x*((M/(D*j))*(h : ℝ)))) • dyadicCutoffSchwartz x
  let A := fourier h ((T/(D*j) : ℝ) : UnitAddCircle)
  have hphase (ξ : ℝ) :
      (Real.fourierChar (-(((D*ξ+T)/M)*((M/(D*j))*(h : ℝ)))) : ℂ) * A =
        fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
    dsimp only [A]
    rw [Real.fourierChar_apply,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
    congr 1
    push_cast
    have h₁ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have h₂ : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have h₃ : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp [h₁,h₂,h₃]
    ring
  have hchange : (∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle)) = (M/D) • ((∫ x : ℝ, E x)*A) := by
    calc
      _ = ∫ ξ : ℝ, (fun x : ℝ => E x*A) ((D*ξ+T)/M) := by
        apply integral_congr_ae
        filter_upwards with ξ
        rw [← hphase]
        simp only [E,Circle.smul_def,smul_eq_mul]
        ring
      _ = (M/D) • ∫ x : ℝ, E x*A := integral_affine_div (fun x => E x*A) hD hM T
      _ = _ := by rw [integral_mul_const]
  rw [hchange,SchwartzMap.fourier_coe,Real.fourier_real_eq]
  change ((M/(D*j)) • (∫ x : ℝ, E x))*A = (1/j : ℝ) • ((M/D) • ((∫ x : ℝ, E x)*A))
  rw [smul_smul,show (1/j)*(M/D)=M/(D*j) by ring,smul_mul_assoc]

#print axioms dyadicFourier_smallPhase_separated

end TwinH2.Linnik

