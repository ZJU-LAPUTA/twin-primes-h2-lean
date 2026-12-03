import H2BFISeparatedFourier
import H2BFISeparatedCutoff

/-! The separated Fourier row for the original CRT nonzero frequency at a fixed full gcd. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

/-- The cofactor of the varying column index in the full CRT period. -/
def separatedD (r t s : ℕ) : ℝ := ((r*t : ℕ) : ℝ)*((s/t : ℕ) : ℝ)

/-- The shift and the inverse character depend on the arithmetic data. The
zero frequency is omitted exactly as in the original Poisson remainder. -/
def separatedInversePhase (n₁ n₂ j v : ℕ) (ell h : ℤ) : ℂ :=
  if h=0 then 0 else
    fourier h (((-2 : ℝ)*(ell : ℝ)*(wPhaseInverse (n₂*j) (n₁*v) : ℝ)/
      ((n₁ : ℝ)*v) : ℝ) : UnitAddCircle)

/-- An exact identity for an individual compatible row. The signed quotient in the
arithmetic character is independent of the varying column j. -/
theorem crtNonzeroFrequency_separated_row {r t j s n₁ n₂ : ℕ} (hr : 0<r) (ht : 0<t)
    (hj : 0<j) (hs : 0<s) (hn₁ : 0<n₁) (hn : n₁.Coprime n₂) (hg : (t*j).gcd s=t)
    (hc : crtCompatible (r*(t*j)) (r*s) n₁ n₂) {M : ℝ} (hM : 0<M) (h : ℤ) :
    crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h =
    ((1/(j : ℝ)) • ∫ ξ : ℝ, separatedCutoff (separatedD r t s) M (2/(n₁ : ℝ)) ξ *
      fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) *
    separatedInversePhase n₁ n₂ j (s/t) (((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)) h := by
  obtain ⟨ell,hell,hcrt⟩ := crtNonzeroFrequency_full_gcd hr (Nat.mul_pos ht hj) hs hn₁ hn hc
  rw [hg] at hell hcrt
  rw [Nat.mul_div_cancel_left j ht] at hcrt
  have hrti : ((r*t : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr ht).ne'
  have hell' : ((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)=ell := by
    rw [hell,Int.mul_ediv_cancel_left _ hrti]
  rw [hell',hcrt M h]
  by_cases hh : h=0
  · simp [hh,separatedInversePhase]
  simp only [if_neg hh,separatedInversePhase]
  have hdiv : t ∣ s := hg ▸ Nat.gcd_dvd_right (t*j) s
  have hv : 0<s/t := Nat.div_pos (Nat.le_of_dvd hs hdiv) ht
  have hD : 0<separatedD r t s := mul_pos (by exact_mod_cast Nat.mul_pos hr ht)
    (by exact_mod_cast hv)
  have hscale : ((r*t : ℕ) : ℝ)*(j : ℝ)*(s/t : ℕ)=separatedD r t s*j := by
    unfold separatedD
    ring
  have hshift : 2/((n₁ : ℝ)*((r*t : ℕ) : ℝ)*(j : ℝ)*(s/t : ℕ)) =
      (2/(n₁ : ℝ))/(separatedD r t s*j) := by
    rw [div_div]
    unfold separatedD
    congr 1
    ring
  rw [hscale,hshift]
  exact congrArg (fun z : ℂ => z * _)
    (dyadicFourier_smallPhase_separated hD (by exact_mod_cast hj) hM (2/(n₁ : ℝ)) h)

#print axioms crtNonzeroFrequency_separated_row

end TwinH2.Linnik

