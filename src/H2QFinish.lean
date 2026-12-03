import H2QPolar
import H2QDCT
import H2QLimitIntegral

/-! Exact physical-to-normalized integral bridge, closing the pure geometric input. -/
open Real Set Filter MeasureTheory
open scoped Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

theorem window_coordinate_bounds {E X : ℕ} {u : Parameters}
    (hw : InShellWindow E X u) (hlarge : 40*log 2 ≤ log (boxScale u)) :
    2 ≤ u.1 ∧ u.1 ≤ (X:ℝ)+2 ∧
    2 ≤ u.2.1 ∧ u.2.1 ≤ (X:ℝ)+2 ∧
    2 ≤ u.2.2 ∧ u.2.2 ≤ (X:ℝ)+2 := by
  have hwin := hw
  obtain ⟨ha,hb,hc,_,hY,_,_,_⟩ := hw
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have ht : 0 < log (boxScale u) := by linarith
  obtain ⟨ha',hb',hc',_⟩ := window_balanced hwin hlarge
  have lower (v : ℝ) (hv : 1 ≤ v)
      (h : (1/20:ℝ) ≤ log v/log (boxScale u)) : 2 ≤ v := by
    apply (Real.log_le_log_iff (by norm_num : (0:ℝ)<2) (by linarith : 0<v)).mp
    linarith [(le_div_iff₀ ht).1 h]
  have h1 : u.1 ≤ boxScale u := by
    calc u.1 = u.1*1*1 := by ring
         _ ≤ u.1*u.2.1*u.2.2 := by gcongr
  have h2 : u.2.1 ≤ boxScale u := by
    calc u.2.1 = 1*u.2.1*1 := by ring
         _ ≤ u.1*u.2.1*u.2.2 := by gcongr
  have h3 : u.2.2 ≤ boxScale u := by
    calc u.2.2 = 1*1*u.2.2 := by ring
         _ ≤ u.1*u.2.1*u.2.2 := by gcongr
  exact ⟨lower _ ha ha',h1.trans hY,lower _ hb hb',h2.trans hY,
    lower _ hc hc',h3.trans hY⟩

theorem logPullback_window_integrable {E X : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow E X u → 40*log 2 ≤ log (boxScale u)) :
    Integrable (logPullback (windowMajorant E X (sieveMajorant K R))) boxMeasure := by
  let chart (v : Parameters) : Parameters := (exp v.1,exp v.2.1,exp v.2.2)
  let S : Set Parameters := {v | InShellWindow E X (chart v)}
  let J := Icc (log (2:ℝ)) (log ((X:ℝ)+2))
  let C : Set Parameters := J ×ˢ (J ×ˢ J)
  let f (v : Parameters) := exp (v.1+v.2.1+v.2.2) *
    (weightCap E (chart v) * boxDensity (chart v) * sieveMajorant K R (chart v))
  have hS : MeasurableSet S := by
    have h : Continuous chart := by unfold chart; fun_prop
    exact h.measurable (measurable_shellWindow E X)
  have hsub : S ⊆ C := by
    intro v hv
    have hw : InShellWindow E X (chart v) := hv
    obtain ⟨ha,haU,hb,hbU,hc,hcU⟩ := window_coordinate_bounds hw (hlarge _ hw)
    have lower (z : ℝ) (h : (2:ℝ) ≤ exp z) : log 2 ≤ z := by
      simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0:ℝ)<2) h
    have upper (z : ℝ) (h : exp z ≤ (X:ℝ)+2) : z ≤ log ((X:ℝ)+2) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos z) h
    exact ⟨⟨lower _ ha,upper _ haU⟩,⟨lower _ hb,upper _ hbU⟩,lower _ hc,upper _ hcU⟩
  have hcont : ContinuousOn f C := by
    intro v hv
    obtain ⟨⟨ha,_⟩,⟨hb,_⟩,⟨hc,_⟩⟩ := hv
    have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
    have ha0 : 0 < v.1 := hL.trans_le ha
    have hb0 : 0 < v.2.1 := hL.trans_le hb
    have hc0 : 0 < v.2.2 := hL.trans_le hc
    have hla : 0 < log (exp v.1) := by simpa only [Real.log_exp] using ha0
    have hlb : 0 < log (exp v.2.1) := by simpa only [Real.log_exp] using hb0
    have hlc : 0 < log (exp v.2.2) := by simpa only [Real.log_exp] using hc0
    have hlY : 0 < log (exp v.1*exp v.2.1*exp v.2.2) := by
      rw [← Real.exp_add,← Real.exp_add,Real.log_exp]
      linarith
    apply ContinuousAt.continuousWithinAt
    unfold f chart weightCap boxDensity sieveMajorant boxScale
    fun_prop (disch := positivity)
  have hcomp : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn f C boxMeasure := by
    change IntegrableOn f C ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
    exact hcont.integrableOn_compact hcomp
  have heq : logPullback (windowMajorant E X (sieveMajorant K R)) = S.indicator f := by
    funext v
    unfold logPullback windowMajorant
    change exp (v.1+v.2.1+v.2.2) * (if v ∈ S then _ else 0) = S.indicator f v
    by_cases hv : v ∈ S
    · rw [if_pos hv,Set.indicator_of_mem hv]
    · rw [if_neg hv,Set.indicator_of_notMem hv,mul_zero]
  rw [heq]
  exact (integrable_indicator_iff hS).2 (hi.mono_set hsub)

theorem boxDensity_scale (u : Parameters) :
    boxDensity u = ((boxScale u)^2)⁻¹ := by
  simp only [boxDensity,boxScale,mul_pow,mul_inv]
  ring

theorem normalizedShell_pullback {n : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow (boundary n) (boundary (n+1)) u →
      40*log 2 ≤ log (boxScale u)) :
    ∀ s a b : ℝ,
      (log (boundary n : ℝ))^3*s^2 *
        logPullback (windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R))
          (log (boundary n : ℝ)*s*a,log (boundary n : ℝ)*s*b,
            log (boundary n : ℝ)*s*(1-a-b)) =
      normalizedShell n K R (s,a,b) := by
  intro s a b
  let E : ℝ := boundary n
  let T := log (boundary n : ℝ)
  let g := 1-a-b
  let u := logChart (T*s) a b
  let Y := boxScale u
  have hE : 0 < E := by dsimp [E]; unfold boundary; positivity
  have hT : 0 < T := by
    apply Real.log_pos
    have hpow : 1 < (2:ℕ)^(2^n) := Nat.one_lt_pow (by positivity) (by decide)
    exact_mod_cast hpow
  have hsum : T*s*a+T*s*b+T*s*g = T*s := by dsimp [g]; ring
  have hy : Y = exp (T*s) := boxScale_logChart _ _ _
  have hy0 : 0 < Y := hy ▸ Real.exp_pos _
  have hmem : (s,a,b) ∈ normalizedWindow n ↔ InShellWindow (boundary n) (boundary (n+1)) u := Iff.rfl
  change T^3*s^2 * (exp (T*s*a+T*s*b+T*s*g) *
    windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R) u) =
    normalizedShell n K R (s,a,b)
  rw [hsum,← hy]
  by_cases hw : InShellWindow (boundary n) (boundary (n+1)) u
  · have hts : 40*log 2 ≤ T*s := by
      have h := hlarge u hw
      rw [show boxScale u = exp (T*s) from hy,Real.log_exp] at h
      exact h
    have hts0 : 0 < T*s := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
    have hs : 0 < s := (mul_pos_iff_of_pos_left hT).mp hts0
    have hbnd := window_balanced hw (hlarge u hw)
    have he (v : ℝ) : log (exp (T*s*v))/log Y = v := by
      rw [hy,Real.log_exp,Real.log_exp]
      field_simp [hts0.ne']
    change (1/20:ℝ) ≤ log (exp (T*s*a))/log Y ∧
      (1/20:ℝ) ≤ log (exp (T*s*b))/log Y ∧
      (1/20:ℝ) ≤ log (exp (T*s*g))/log Y ∧ _ at hbnd
    rw [he,he,he] at hbnd
    obtain ⟨ha,hb,hg,_⟩ := hbnd
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hg0 : 0 < g := by linarith
    have h8 : log (8:ℝ) = 3*log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      norm_num
    have hcap : weightCap (boundary n) u = (1+2/E)*(T*s+3*log 2)/2 := by
      unfold weightCap
      rw [Real.log_mul (by norm_num) hy0.ne',h8,hy,Real.log_exp]
      rw [max_eq_right (by positivity)]
      dsimp [E]
      ring
    have hsieve : sieveMajorant K R u =
        K*Y/(T*s*(T*s*a)*(T*s*b)*(T*s*g))+R*Y/(T*s)^6 := by
      unfold sieveMajorant
      change K*Y/(log Y*log (exp (T*s*a))*log (exp (T*s*b))*log (exp (T*s*g))) +
        R*Y/(log Y)^6 = _
      rw [hy,Real.log_exp,Real.log_exp,Real.log_exp,Real.log_exp]
    rw [windowMajorant,if_pos hw,hcap,boxDensity_scale,hsieve]
    change _ = if (s,a,b) ∈ normalizedWindow n then normalizedIntegrand E T s a b g K R else 0
    rw [if_pos (hmem.mpr hw)]
    have hcalc := density_times_jacobian (E := E) (T := T) (s := s) (a := a)
      (b := b) (g := g) (Y := Y) K R hT.ne' hs.ne' ha0.ne' hb0.ne' hg0.ne' hy0.ne'
    convert hcalc using 1 <;> ring
  · rw [windowMajorant,if_neg hw,mul_zero,mul_zero]
    change 0 = if (s,a,b) ∈ normalizedWindow n then _ else 0
    rw [if_neg (fun hh => hw (hmem.mp hh))]

theorem physical_integral_eq_normalized {n : ℕ} (K R : ℝ)
    (hlarge : ∀ u : Parameters, InShellWindow (boundary n) (boundary (n+1)) u →
      40*log 2 ≤ log (boxScale u))
    (hN : Integrable (normalizedShell n K R) boxMeasure) :
    (∫ u, windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R) u ∂boxMeasure) =
      ∫ p, normalizedShell n K R p ∂boxMeasure := by
  let F := windowMajorant (boundary n) (boundary (n+1)) (sieveMajorant K R)
  have hF : Integrable F boxMeasure := window_integrable_of_large_scale K R hlarge
  have hG := logPullback_window_integrable K R hlarge
  have hsup : ∀ u : Parameters, ¬(1 < u.1 ∧ 1 < u.2.1 ∧ 1 < u.2.2) → F u = 0 := by
    intro u hu
    have hn : ¬ InShellWindow (boundary n) (boundary (n+1)) u := by
      intro hw
      obtain ⟨ha,_,hb,_,hc,_⟩ := window_coordinate_bounds hw (hlarge u hw)
      exact hu ⟨by linarith,by linarith,by linarith⟩
    simp only [F,windowMajorant,if_neg hn]
  have hT : 0 < log (boundary n : ℝ) := by
    apply Real.log_pos
    have hpow : 1 < (2:ℕ)^(2^n) := Nat.one_lt_pow (by positivity) (by decide)
    exact_mod_cast hpow
  rw [integral_exp_pullback F hF hG hsup,
    integral_log_polar _ hT _ hG,boxIntegral_eq_iterated _ hN]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with a
  apply integral_congr_ae
  filter_upwards with b
  exact normalizedShell_pullback K R hlarge s a b

theorem windowQuadrature_proved : WindowQuadrature := by
  intro K R hK hR
  refine ⟨eventually_integrable_window K R,?_⟩
  have hlim := normalizedShell_integral_tendsto hK hR
  rw [integral_limitingShell] at hlim
  apply hlim.congr'
  filter_upwards [eventually_normalized_dominated hK hR,
    log_boundary_tendsto.eventually_ge_atTop (43*log 2)] with n hdom hn
  have hN : Integrable (normalizedShell n K R) boxMeasure :=
    (integrable_normalized_bound _).mono' (measurable_normalizedShell n K R).aestronglyMeasurable
      (Eventually.of_forall hdom)
  have hlarge : ∀ u : Parameters, InShellWindow (boundary n) (boundary (n+1)) u →
      40*log 2 ≤ log (boxScale u) := by
    intro u hw
    have hE : 0 < (boundary n : ℝ) := by unfold boundary; positivity
    obtain ⟨ha,hb,hc,hEY,_⟩ := hw
    have hY : 0 < boxScale u := by unfold boxScale; positivity
    have hlog := Real.log_le_log hE hEY.le
    have h8 : log (8:ℝ) = 3*log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      norm_num
    rw [Real.log_mul (by norm_num) hY.ne',h8] at hlog
    linarith
  exact (physical_integral_eq_normalized K R hlarge hN).symm

theorem fixedWindowBudget_proved {R : ℝ} (hR : 0 ≤ R) : FixedWindowBudget R := by
  have hK : 0 ≤ fixedBoxCoefficient := by norm_num [fixedBoxCoefficient]
  have hmargin : fixedBoxCoefficient/2*(133/1280) < (49/200:ℝ) := by
    norm_num [fixedBoxCoefficient]
  have hI := mul_le_mul_of_nonneg_left angular_integral_bound (by positivity : 0 ≤ fixedBoxCoefficient/2)
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have h := (windowQuadrature_proved fixedBoxCoefficient R hK hR).2
  exact ((tendsto_order.1 h).2 _ (mul_lt_mul_of_pos_right (hI.trans_lt hmargin) hL)).mono
    (fun _ hn => hn.le)

/-- The pure quadrature assumption has been discharged; only the actual sieve estimate remains. -/
theorem h2_of_fixed_short_boxes_no_geometry {R : ℝ} (hR : 0 ≤ R)
    (hbox : SievedShortBoxEstimate fixedBoxCoefficient R) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_ordered_shells (orderedShell_of_one_window_upper hbox (fixedWindowBudget_proved hR))

end TwinH2.BoxSum
