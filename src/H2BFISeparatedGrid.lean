import H2BFISeparatedCutoff

/-! Finite Fourier separation with a common real variable and arbitrary complex column weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Real Finset
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

/-- At fixed t, ξ, and column scale Q, this coefficient depends only on h and j. -/
def separatedAlpha (f : ℕ → ℂ) (t : ℕ) (Q ξ : ℝ) (h : ℤ) (j : ℕ) : ℂ :=
  f (t*j)*((Q/(j : ℝ) : ℝ) : ℂ)*fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)

theorem separatedAlpha_norm (f : ℕ → ℂ) (t : ℕ) {Q : ℝ} (hQ : 0≤Q)
    (ξ : ℝ) (h : ℤ) (j : ℕ) :
    ‖separatedAlpha f t Q ξ h j‖=‖f (t*j)‖*(Q/(j : ℝ)) := by
  simp only [separatedAlpha,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hQ (Nat.cast_nonneg _)),fourier_apply,Circle.norm_coe,mul_one]

theorem separatedAlpha_norm_le_one (f : ℕ → ℂ) (t : ℕ) {Q : ℝ} (hQ : 0<Q)
    (ξ : ℝ) (h : ℤ) (j : ℕ) (hj : Q≤j) (hf : ‖f (t*j)‖≤1) :
    ‖separatedAlpha f t Q ξ h j‖≤1 := by
  rw [separatedAlpha_norm f t hQ.le]
  calc
    _ ≤ 1*(Q/(j : ℝ)) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ 1 := by simpa using (div_le_one (lt_of_lt_of_le hQ hj)).mpr hj

private theorem separatedAlpha_continuous (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (h : ℤ) (j : ℕ) :
    Continuous (fun ξ : ℝ => separatedAlpha f t Q ξ h j) := by
  unfold separatedAlpha
  simp_rw [fourier_coe_apply]
  fun_prop

/-- The finite frequency window may depend on j. Both integrations use the
same D,M,T, while the arithmetic coefficients ρ are arbitrary complex numbers. -/
theorem separated_weighted_grid (f : ℕ → ℂ) (t : ℕ) {D M Q : ℝ}
    (hD : 0<D) (hM : 0<M) (hQ : 0<Q) (T : ℝ) (J : Finset ℕ) (H : ℕ → Finset ℤ)
    (hj : ∀ j ∈ J, 0<j) (ρ : ℕ → ℤ → ℂ) :
    (∑ j ∈ J, ∑ h ∈ H j, f (t*j)*
      ((1/(j : ℝ)) • ∫ ξ : ℝ, separatedCutoff D M T ξ *
        fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) * ρ j h) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ : ℝ, separatedCutoff D M T ξ *
      (∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j * ρ j h) := by
  let G (j : ℕ) (h : ℤ) (ξ : ℝ) := separatedCutoff D M T ξ *
    (separatedAlpha f t Q ξ h j * ρ j h)
  have hG (j : ℕ) (h : ℤ) : Integrable (G j h) :=
    separatedCutoff_mul_integrable hD hM T
      ((separatedAlpha_continuous f t Q h j).mul continuous_const)
  have hsum : (∫ ξ : ℝ, ∑ j ∈ J, ∑ h ∈ H j, G j h ξ) =
      ∑ j ∈ J, ∑ h ∈ H j, ∫ ξ : ℝ, G j h ξ := by
    rw [integral_finsetSum J (fun j _ => integrable_finsetSum (H j) (fun h _ => hG j h))]
    exact sum_congr rfl (fun j _ => integral_finsetSum (H j) (fun h _ => hG j h))
  calc
    _ = ∑ j ∈ J, ∑ h ∈ H j, ((1/Q : ℝ) : ℂ) * (∫ ξ : ℝ, G j h ξ) := by
      apply sum_congr rfl
      intro j hJ
      apply sum_congr rfl
      intro h _
      have he : (∫ ξ : ℝ, G j h ξ) =
          (∫ ξ : ℝ, separatedCutoff D M T ξ * fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) *
            (f (t*j)*((Q/(j : ℝ) : ℝ) : ℂ)*ρ j h) := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with ξ
        dsimp only [G,separatedAlpha]
        ring
      rw [he,Complex.real_smul]
      push_cast
      have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast (hj j hJ).ne'
      field_simp [hQc,hjc]
    _ = ((1/Q : ℝ) : ℂ) * (∑ j ∈ J, ∑ h ∈ H j, ∫ ξ : ℝ, G j h ξ) := by
      simp only [mul_sum]
    _ = _ := by
      rw [← hsum]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [G,mul_sum]

#print axioms separatedAlpha_norm
#print axioms separatedAlpha_norm_le_one
#print axioms separated_weighted_grid

end TwinH2.Linnik

