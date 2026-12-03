import H2BFISeparatedSum

/-! Original modulus guards and injectively indexed signed Fourier windows on a full gcd. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform

namespace TwinH2.Linnik

theorem masked_natural_gcd_grid {r t s p d : ℕ} (hr : 0<r) (ht : 0<t) (hs : 0<s)
    (hp : 0<p) (hpd : p.Coprime d) {μ Q' : ℝ} (hμ : 0<μ) (hQ' : 0<Q')
    (D U : Finset ℕ) (H : ℕ) (f : ℕ → ℂ) (hU : ∀ j ∈ U, 0<j)
    (κ : ℕ → ℤ) (hκ : Function.Injective κ) :
    (∑ j ∈ U, if r*(t*j) ∈ D ∧ r*(t*s) ∈ D ∧ (t*j).gcd (t*s)=t then
        ∑ h ∈ Icc 1 H, f (t*j)*crtNonzeroFrequency μ (r*(t*j)) (r*(t*s)) p d (κ h)
      else 0) =
    ((1/Q' : ℝ) : ℂ) * ∫ ξ : ℝ, separatedCutoff (separatedD r t (t*s)) μ (2/(p : ℝ)) ξ *
      (∑ j ∈ U, ∑ h ∈ Icc 1 H, separatedAlpha f t Q' ξ (κ h) j *
        (if r*(t*j) ∈ D ∧ r*(t*s) ∈ D ∧ (t*j).gcd (t*s)=t ∧
            crtCompatible (r*(t*j)) (r*(t*s)) p d then
          separatedInversePhase p d j ((t*s)/t) (((d : ℤ)-p)/((r*t : ℕ) : ℤ)) (κ h) else 0)) := by
  let fm (q : ℕ) := if r*q ∈ D ∧ r*(t*s) ∈ D then f q else 0
  have hD : 0<separatedD r t (t*s) := by
    rw [separatedD_eq_mul (Nat.dvd_mul_right t s)]
    positivity
  have he := crtNonzeroFrequency_separated_full_grid hr ht (Nat.mul_pos ht hs) hp hpd hμ hQ'
    fm U (fun _ => (Icc 1 H).image κ) hU
  calc
    _ = ∑ j ∈ U, if (t*j).gcd (t*s)=t then
        ∑ z ∈ (Icc 1 H).image κ, fm (t*j)*crtNonzeroFrequency μ (r*(t*j)) (r*(t*s)) p d z else 0 := by
      apply sum_congr rfl
      intro j _
      simp only [sum_image hκ.injOn]
      by_cases ha : r*(t*j) ∈ D
      · by_cases hb : r*(t*s) ∈ D
        · simp [fm,ha,hb]
        · simp [fm,hb]
      · simp [fm,ha]
    _ = _ := by
      rw [he,← separatedCutoff_integral_Icc hD hμ]
      apply congrArg (fun z : ℂ => ((1/Q' : ℝ) : ℂ)*z)
      apply integral_congr_ae
      filter_upwards with ξ
      apply congrArg (fun z : ℂ => separatedCutoff (separatedD r t (t*s)) μ (2/(p : ℝ)) ξ*z)
      apply sum_congr rfl
      intro j _
      rw [sum_image hκ.injOn]
      apply sum_congr rfl
      intro h _
      by_cases ha : r*(t*j) ∈ D
      · by_cases hb : r*(t*s) ∈ D
        · simp [fm,ha,hb,separatedAlpha]
        · simp [fm,hb,separatedAlpha]
      · simp [fm,ha,separatedAlpha]

#print axioms masked_natural_gcd_grid

end TwinH2.Linnik

