import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Sliding dyadic boxes and their radial and angular integrals for the H2 half-weight. -/

open Real MeasureTheory Set Filter
open scoped BigOperators

namespace TwinH2.BoxSum

abbrev Triple := ℕ × ℕ × ℕ
abbrev Parameters := ℝ × ℝ × ℝ

noncomputable def boxMeasure : Measure Parameters :=
  (volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))

/-- The dyadic box convention is `u < q ≤ 2*u`, including the lower endpoint for u. -/
noncomputable def dyadicKernel (q : ℝ) : ℝ → ℝ :=
  (Set.Ico (q/2) q).indicator (fun u => (u^2)⁻¹)

theorem reciprocal_as_dyadic_integral {q : ℝ} (hq : 0 < q) :
    (∫ u in q/2..q, (u^2)⁻¹) = q⁻¹ := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (q/2) q := by
    rw [Set.uIcc_of_le (by linarith : q/2 ≤ q)]
    intro h
    linarith [h.1]
  calc
    _ = ∫ u in q/2..q, u^(-2 : ℤ) := by
      apply intervalIntegral.integral_congr
      intro u _
      norm_num [zpow_neg, inv_pow]
    _ = q⁻¹ := by
      rw [integral_zpow (n := (-2 : ℤ)) (Or.inr ⟨by norm_num, h0⟩)]
      norm_num
      <;> field_simp [hq.ne']
      <;> ring

theorem dyadicKernel_integrable {q : ℝ} (hq : 0 < q) :
    Integrable (dyadicKernel q) := by
  have hcont : ContinuousOn (fun u : ℝ => (u^2)⁻¹) (Set.uIcc (q/2) q) := by
    rw [Set.uIcc_of_le (by linarith : q/2 ≤ q)]
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  apply (integrable_indicator_iff measurableSet_Ico).2
  exact (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith : q/2 ≤ q)).1
    hcont.intervalIntegrable

theorem integral_dyadicKernel {q : ℝ} (hq : 0 < q) :
    (∫ u, dyadicKernel q u) = q⁻¹ := by
  rw [dyadicKernel, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : q/2 ≤ q)]
  exact reciprocal_as_dyadic_integral hq

noncomputable def tupleKernel (t : Triple) (u : Parameters) : ℝ :=
  dyadicKernel t.1 u.1 * (dyadicKernel t.2.1 u.2.1 * dyadicKernel t.2.2 u.2.2)

theorem tupleKernel_integrable {t : Triple}
    (ha : 0 < t.1) (hb : 0 < t.2.1) (hc : 0 < t.2.2) :
    Integrable (tupleKernel t) boxMeasure :=
  (dyadicKernel_integrable (q := (t.1 : ℝ)) (by exact_mod_cast ha)).mul_prod
    ((dyadicKernel_integrable (q := (t.2.1 : ℝ)) (by exact_mod_cast hb)).mul_prod
      (dyadicKernel_integrable (q := (t.2.2 : ℝ)) (by exact_mod_cast hc)))

theorem integral_tupleKernel {t : Triple}
    (ha : 0 < t.1) (hb : 0 < t.2.1) (hc : 0 < t.2.2) :
    (∫ u, tupleKernel t u ∂boxMeasure) = ((t.1 : ℝ)*t.2.1*t.2.2)⁻¹ := by
  unfold tupleKernel boxMeasure
  rw [integral_prod_mul (dyadicKernel (t.1 : ℝ))
    (fun v : ℝ × ℝ => dyadicKernel t.2.1 v.1 * dyadicKernel t.2.2 v.2),
    integral_prod_mul (dyadicKernel (t.2.1 : ℝ)) (dyadicKernel (t.2.2 : ℝ)),
    integral_dyadicKernel (by exact_mod_cast ha : 0 < (t.1 : ℝ)),
    integral_dyadicKernel (by exact_mod_cast hb : 0 < (t.2.1 : ℝ)),
    integral_dyadicKernel (by exact_mod_cast hc : 0 < (t.2.2 : ℝ))]
  simp [mul_comm,mul_assoc]

/-- The radial main term is exactly log 2 for any positive lower radius. -/
theorem radial_integral {T : ℝ} (hT : 0 < T) :
    (∫ t in T..(2*T), 1/t) = log 2 := by
  rw [integral_one_div_of_pos hT (by positivity)]
  rw [show 2*T/T = 2 by field_simp [hT.ne']]

theorem radial_error_integral {T : ℝ} (hT : 0 < T) :
    (∫ t in T..(2*T), (t^2)⁻¹) = (2*T)⁻¹ := by
  have h := reciprocal_as_dyadic_integral (q := 2*T) (by positivity)
  rwa [show 2*T/2 = T by ring] at h

/-- The sorted half of the angular triangle integrates to the one-variable density used by H2. -/
theorem angular_slice_integral {a : ℝ} (ha : a ∈ Set.Icc (1/10 : ℝ) (1/5)) :
    (∫ b in (2/5 : ℝ)..((1-a)/2), 1/(a*b*(1-a-b))) =
      log ((3-5*a)/2)/(a*(1-a)) := by
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : 0 < 1-a := by linarith [ha.2]
  have hor : (2/5 : ℝ) ≤ (1-a)/2 := by linarith [ha.2]
  have pos (x : ℝ) (hx : x ∈ Set.uIcc (2/5 : ℝ) ((1-a)/2)) :
      0 < x ∧ 0 < 1-a-x := by
    rw [Set.uIcc_of_le hor] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let F := fun x : ℝ => (log x-log (1-a-x))/(a*(1-a))
  have hder (x : ℝ) (hx : x ∈ Set.uIcc (2/5 : ℝ) ((1-a)/2)) :
      HasDerivAt F (1/(a*x*(1-a-x))) x := by
    obtain ⟨hx0,hx1⟩ := pos x hx
    have D := (((hasDerivAt_id x).log hx0.ne').sub
      (((hasDerivAt_const x (1-a)).sub (hasDerivAt_id x)).log hx1.ne')).div_const (a*(1-a))
    have hval : 1/(a*x*(1-a-x)) =
        (1/x-(0-1)/(1-a-x))/(a*(1-a)) := by
      field_simp [hx0.ne',hx1.ne',ha0.ne',ha1.ne']
      <;> ring
    rw [hval]
    exact D
  have hcont : ContinuousOn (fun x : ℝ => 1/(a*x*(1-a-x)))
      (Set.uIcc (2/5 : ℝ) ((1-a)/2)) := by
    intro x hx
    obtain ⟨hx0,hx1⟩ := pos x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  dsimp only [F]
  rw [show 1-a-(1-a)/2 = (1-a)/2 by ring, sub_self, zero_div, zero_sub, ← neg_div,
    neg_sub, ← Real.log_div (by linarith [ha.2] : 1-a-2/5 ≠ 0) (by norm_num)]
  rw [show (1-a-2/5)/(2/5) = (3-5*a)/2 by ring]


/-- Enlarging the radial interval by c at both ends costs at most 3c/T. -/
theorem radial_padding {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) (hsmall : 2*c ≤ T) :
    (∫ t in (T-c)..(2*T+c), 1/t) ≤ log 2 + 3*c/T := by
  have hleft : 0 < T-c := by linarith
  have hright : 0 < 2*T+c := by linarith
  have hden : 0 < 2*(T-c) := by positivity
  have hratio : 0 < 1+3*c/(2*(T-c)) := by positivity
  rw [integral_one_div_of_pos hleft hright,
    show (2*T+c)/(T-c) = 2*(1+3*c/(2*(T-c))) by field_simp [hleft.ne']; ring,
    Real.log_mul (by norm_num) hratio.ne']
  have hlog := Real.log_le_sub_one_of_pos hratio
  have hquot : 3*c/(2*(T-c)) ≤ 3*c/T :=
    div_le_div_of_nonneg_left (by positivity) hT (by linarith)
  linarith

/-- Exact iterated main term after the log-radius/angular change of variables. -/
theorem polar_main_term {T : ℝ} (hT : 0 < T) (K : ℝ) :
    (∫ t in T..(2*T), ∫ a in (1/10 : ℝ)..(1/5 : ℝ),
      ∫ b in (2/5 : ℝ)..((1-a)/2), ((K/2)/t)*(1/(a*b*(1-a-b)))) =
      ((K/2)*(∫ a in (1/10 : ℝ)..(1/5 : ℝ),
        log ((3-5*a)/2)/(a*(1-a))))*log 2 := by
  let I := ∫ a in (1/10 : ℝ)..(1/5 : ℝ), log ((3-5*a)/2)/(a*(1-a))
  calc
    _ = ∫ t in T..(2*T), ((K/2)*I)*(1/t) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      have hinner : (∫ a in (1/10 : ℝ)..(1/5 : ℝ),
          ∫ b in (2/5 : ℝ)..((1-a)/2), ((K/2)/t)*(1/(a*b*(1-a-b)))) =
          ((K/2)/t)*I := by
        dsimp only [I]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro a ha
        dsimp only
        rw [Set.uIcc_of_le (by norm_num : (1/10 : ℝ) ≤ 1/5)] at ha
        rw [intervalIntegral.integral_const_mul, angular_slice_integral ha]
      rw [hinner]
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul, radial_integral hT]

end TwinH2.BoxSum
