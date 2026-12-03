import TwinH2BoxSums

/-! Passage from uniform post-sieve counts to the existing H2 shell statement. -/

open Finset Real MeasureTheory Set Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

/-- In logarithmic coordinates the angular errors are absolute constants before division by log Y. -/
theorem window_log_bounds {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u) :
    let T := log (boxScale u)
    T = log u.1 + log u.2.1 + log u.2.2 ∧
    T/10-(11/10)*log 2 < log u.1 ∧
    2*T/5-(7/5)*log 2 < log u.2.1 ∧
    log u.2.1 ≤ log u.2.2 + log 2 := by
  obtain ⟨hu1,hu2,hu3,_,_,ha,hb,hbc⟩ := hw
  have ha0 : 0 < u.1 := by linarith
  have hb0 : 0 < u.2.1 := by linarith
  have hc0 : 0 < u.2.2 := by linarith
  have hY : 0 < boxScale u := by unfold boxScale; positivity
  have hA := Real.log_lt_log (by positivity : 0 < boxScale u/2) ha
  have hB := Real.log_lt_log (by positivity : 0 < (boxScale u/2)^2) hb
  have hC := Real.log_le_log hb0 hbc
  rw [Real.log_div hY.ne' (by norm_num), Real.log_pow, Real.log_mul (by norm_num) ha0.ne'] at hA
  rw [Real.log_pow, Real.log_pow, Real.log_div hY.ne' (by norm_num),
    Real.log_mul (by norm_num) hb0.ne'] at hB
  rw [Real.log_mul (by norm_num) hc0.ne'] at hC
  norm_num at hA hB
  dsimp only
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  unfold boxScale
  rw [Real.log_mul (mul_pos ha0 hb0).ne' hc0.ne', Real.log_mul ha0.ne' hb0.ne']

/-- All three local exponents belong to the 1/20-balanced range of the sieve. -/
theorem window_balanced {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 40*log 2 ≤ log (boxScale u)) :
    (1/20 : ℝ) ≤ log u.1 / log (boxScale u) ∧
    (1/20 : ℝ) ≤ log u.2.1 / log (boxScale u) ∧
    (1/20 : ℝ) ≤ log u.2.2 / log (boxScale u) ∧
    log u.1 / log (boxScale u) + log u.2.1 / log (boxScale u) +
      log u.2.2 / log (boxScale u) = 1 := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hT : 0 < log (boxScale u) := by linarith
  obtain ⟨hs,ha,hb,hc⟩ := window_log_bounds hw
  refine ⟨(le_div_iff₀ hT).2 (by linarith),
    (le_div_iff₀ hT).2 (by linarith),(le_div_iff₀ hT).2 (by linarith),?_⟩
  rw [← add_div, ← add_div, ← hs, div_self hT.ne']

/-- On large shells the first chosen factor lies in the short-variable range of the fixed IP input. -/
theorem window_short_exponent {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 400*log 2 ≤ log (boxScale u)) :
    (9/100 : ℝ) ≤ log u.1 / log (boxScale u) ∧
      log u.1 / log (boxScale u) ≤ (21/100 : ℝ) := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hT : 0 < log (boxScale u) := by linarith
  obtain ⟨hs,ha,hb,hc⟩ := window_log_bounds hw
  exact ⟨(le_div_iff₀ hT).2 (by linarith), (div_le_iff₀ hT).2 (by linarith)⟩

/-- Both large factor exponents meet the 39/100 lower cutoff of the fixed split input.
The denominator may also move up to the doubled product scale. -/
theorem window_large_exponents {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 400*log 2 ≤ log (boxScale u)) {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) (log 2)) :
    (39/100 : ℝ) ≤ log u.2.1/(log (boxScale u)+e) ∧
      (39/100 : ℝ) ≤ log u.2.2/(log (boxScale u)+e) := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden : 0 < log (boxScale u)+e := by linarith [he.1]
  obtain ⟨_,_,hb,hc⟩ := window_log_bounds hw
  exact ⟨(le_div_iff₀ hden).2 (by linarith [he.2]),
    (le_div_iff₀ hden).2 (by linarith [he.2])⟩

/-- The same short-variable range survives shifting the factor and the product scales by
independent dyadic endpoint logarithms, including the split from Y to 2Y. -/
theorem window_short_split_exponent {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 500*log 2 ≤ log (boxScale u)) {d e : ℝ}
    (hd : d ∈ Set.Icc (0 : ℝ) (log 2)) (he : e ∈ Set.Icc (0 : ℝ) (log 2)) :
    (9/100 : ℝ) ≤ (log u.1+d)/(log (boxScale u)+e) ∧
      (log u.1+d)/(log (boxScale u)+e) ≤ (21/100 : ℝ) := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden : 0 < log (boxScale u)+e := by linarith [he.1]
  obtain ⟨hs,ha,hb,hc⟩ := window_log_bounds hw
  exact ⟨(le_div_iff₀ hden).2 (by linarith [hd.1,he.2]),
    (div_le_iff₀ hden).2 (by linarith [hd.2,he.1])⟩

noncomputable def sieveMajorant (K R : ℝ) (u : Parameters) : ℝ :=
  let Y := boxScale u
  K*Y/(log Y*log u.1*log u.2.1*log u.2.2) + R*Y/(log Y)^6

/-- A single post-sieve bound on the actual short-variable range, uniform in the three exponents. -/
def SievedShortBoxEstimate (K R : ℝ) : Prop :=
  ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, (9/100 : ℝ) ≤ a → a ≤ (21/100 : ℝ) →
    (39/100 : ℝ) ≤ b → (39/100 : ℝ) ≤ c → a+b+c = 1 →
    (((boxTriples Y a b c).filter (fun t => Nat.Prime (tripleProduct t-2))).card : ℝ) ≤
      K*Y/(log Y*(a*log Y)*(b*log Y)*(c*log Y)) + R*Y/(log Y)^6

/-- Approaching the limiting 4/7 coefficient allows the threshold and the error constant to vary. -/
def PostSieveBoxBound (K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 ≤ R ∧ SievedShortBoxEstimate (K+δ) R

private theorem le_boundary (n : ℕ) : n ≤ boundary n := by
  have h (m : ℕ) : m ≤ 2^m := by
    induction m with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      have hpos : 0 < 2^k := by positivity
      omega
  exact (h n).trans (h (2^n))

theorem boundary_succ_square (n : ℕ) : boundary (n+1) = (boundary n)^2 := by
  unfold boundary
  rw [show (2:ℕ)^(n+1) = 2^n*2 by rw [pow_succ], pow_mul]

theorem log_boundary_tendsto : Tendsto (fun n : ℕ => log (boundary n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => le_boundary n) tendsto_id))

private theorem boundary_le_succ (n : ℕ) : boundary n ≤ boundary (n+1) := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)

theorem eventual_majorant_of_short_boxes {K R : ℝ} (hY : SievedShortBoxEstimate K R) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Parameters,
      InShellWindow (boundary n) (boundary (n+1)) u →
      ((shiftedPrimeBox u).card : ℝ) ≤ sieveMajorant K R u := by
  obtain ⟨Y₀,hY₀⟩ := Filter.eventually_atTop.mp hY
  obtain ⟨N,hN⟩ := exists_nat_ge (max Y₀ (exp (400*log 2)))
  filter_upwards [eventually_ge_atTop (8*N)] with n hn
  intro u hw
  let Y := boxScale u
  have hprev : 8*(N : ℝ) ≤ (boundary n : ℝ) := by exact_mod_cast hn.trans (le_boundary n)
  have hwr := hw.2.2.2.1
  have hNY : (N : ℝ) ≤ Y := by change _ ≤ boxScale u; linarith
  have hYbig := ((le_max_right Y₀ (exp (400*log 2))).trans hN).trans hNY
  have hYpos : 0 < Y := (Real.exp_pos _).trans_le hYbig
  have hTbig : 400*log 2 ≤ log Y := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos (400*log 2)) hYbig)
  have hTpos : 0 < log Y := by linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have ⟨_,_,_,hs⟩ := window_balanced hw (by dsimp only [Y] at hTbig; linarith)
  have hlarge := window_large_exponents hw hTbig (e := 0) ⟨le_rfl,hk.le⟩
  rw [add_zero] at hlarge
  obtain ⟨hb,hc⟩ := hlarge
  have ⟨haLo,haHi⟩ := window_short_exponent hw hTbig
  let a := log u.1/log Y
  let b := log u.2.1/log Y
  let c := log u.2.2/log Y
  have hv (v : ℝ) (hv0 : 0 < v) : Y^(log v/log Y) = v := by
    rw [Real.rpow_def_of_pos hYpos, show log Y*(log v/log Y)=log v by field_simp [hTpos.ne'], Real.exp_log hv0]
  have he (v : ℝ) : (log v/log Y)*log Y = log v := by field_simp [hTpos.ne']
  have hpts : (Y^a,Y^b,Y^c) = u := by
    obtain ⟨p,q,r,_,_,_,_,_⟩ := hw
    apply Prod.ext
    · exact hv _ (by linarith)
    · exact Prod.ext (hv _ (by linarith)) (hv _ (by linarith))
  have h := hY₀ Y (((le_max_left Y₀ _).trans hN).trans hNY) a b c haLo haHi hb hc hs
  rw [← shiftedPrimeBox_at_scale, hpts] at h
  simpa only [a,b,c,he,sieveMajorant,Y] using h


theorem eventual_box_majorant {K : ℝ} (hbox : PostSieveBoxBound K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ u : Parameters,
      InShellWindow (boundary n) (boundary (n+1)) u →
      ((shiftedPrimeBox u).card : ℝ) ≤ sieveMajorant (K+δ) R u := by
  obtain ⟨R,hR,h⟩ := hbox δ hδ
  exact ⟨R,hR,eventual_majorant_of_short_boxes h⟩

/-- Scalar Jacobian in the normalized log coordinates (s,a,b), with g = 1-a-b. -/
theorem log_coordinates_det (T s a b u v w : ℝ) :
    Matrix.det (!![T*a*u, T*s*u, 0; T*b*v, 0, T*s*v;
      T*(1-a-b)*w, -(T*s*w), -(T*s*w)] : Matrix (Fin 3) (Fin 3) ℝ) =
      T^3*s^2*(u*v*w) := by
  rw [Matrix.det_fin_three]
  simp
  <;> ring

noncomputable def normalizedIntegrand (E T s a b g K R : ℝ) : ℝ :=
  (1+2/E)/2 * (1+3*log 2/(T*s)) * (K/(s*a*b*g)+R/(T^2*s^3))

/-- The sixth power in the additive box remainder leaves a radial factor 1/T². -/
theorem density_times_jacobian {E T s a b g Y : ℝ} (K R : ℝ)
    (hT : T ≠ 0) (hs : s ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0) (hY : Y ≠ 0) :
    ((1+2/E)*(T*s+3*log 2)/2) * (Y^2)⁻¹ *
      (K*Y/(T*s*(T*s*a)*(T*s*b)*(T*s*g))+R*Y/(T*s)^6) * (T^3*s^2*Y) =
      normalizedIntegrand E T s a b g K R := by
  unfold normalizedIntegrand
  by_cases hE : E = 0
  · subst E
    simp only [div_zero, add_zero]
    field_simp [hT,hs,ha,hb,hg,hY]
  · field_simp [hE,hT,hs,ha,hb,hg,hY]
 

/-- An explicit bound independent of the shell index for applying dominated convergence. -/
theorem normalizedIntegrand_bound {E T s a b g K R : ℝ}
    (hE : 2 ≤ E) (hT : 1 ≤ T) (hs : 1/2 ≤ s)
    (ha : 1/20 ≤ a) (hb : 1/20 ≤ b) (hg : 1/20 ≤ g) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    |normalizedIntegrand E T s a b g K R| ≤ (1+6*log 2)*(16000*K+8*R) := by
  have hEp : 0 < E := by linarith
  have hTp : 0 < T := by linarith
  have hsp : 0 < s := by linarith
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have hgp : 0 < g := by linarith
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hD : (1/16000:ℝ) ≤ s*a*b*g := by
    calc
      (1/16000:ℝ) = (1/2)*(1/20)*(1/20)*(1/20) := by norm_num
      _ ≤ s*a*b*g := by gcongr
  have hP : (1/8:ℝ) ≤ T^2*s^3 := by
    calc
      (1/8:ℝ) = 1^2*(1/2)^3 := by norm_num
      _ ≤ T^2*s^3 := by gcongr
  have hTS : (1/2:ℝ) ≤ T*s := by
    calc
      (1/2:ℝ) = 1*(1/2) := by ring
      _ ≤ T*s := by gcongr
  have hA : (1+2/E)/2 ≤ 1 := by
    have hd := (div_le_one hEp).2 hE
    linarith
  have hB : 1+3*log 2/(T*s) ≤ 1+6*log 2 := by
    have ht := div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*log 2) (by norm_num : (0:ℝ)<1/2) hTS
    linarith
  have hC : K/(s*a*b*g)+R/(T^2*s^3) ≤ 16000*K+8*R := by
    have h1 := div_le_div_of_nonneg_left hK (by norm_num : (0:ℝ)<1/16000) hD
    have h2 := div_le_div_of_nonneg_left hR (by norm_num : (0:ℝ)<1/8) hP
    linarith
  unfold normalizedIntegrand
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 1*(1+6*log 2)*(16000*K+8*R) := by gcongr
    _ = _ := by ring

/-- A question in real analysis alone: integrate the explicit envelope over the padded shell.
It has no prime count, sieve weight, or arithmetic sequence as a parameter. -/
def WindowQuadrature : Prop :=
  ∀ K R : ℝ, 0 ≤ K → 0 ≤ R →
    let M := sieveMajorant K R
    (∀ᶠ n : ℕ in atTop, Integrable (windowMajorant (boundary n) (boundary (n+1)) M) boxMeasure) ∧
    Tendsto (fun n : ℕ =>
      ∫ u, windowMajorant (boundary n) (boundary (n+1)) M u ∂boxMeasure)
      atTop (𝓝 ((K/2)*(∫ s in (1/10 : ℝ)..(1/5 : ℝ), angularDensity s)*log 2))

/-- Fixed-level boxes suffice for the exact local statement used by the original Lean development. -/
theorem wuShell_of_postSieve (hbox : PostSieveBoxBound (7*(11011/16384 : ℝ)))
    (hgeom : WindowQuadrature) : WuShellAsymptotic := by
  let I := ∫ s in (1/10 : ℝ)..(1/5 : ℝ), angularDensity s
  let K : ℝ := 7*(11011/16384)
  intro ε hε
  let δ := ε/(|I|+1)
  have hden : 0 < |I|+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hδI : δ*I ≤ ε := by
    calc
      δ*I ≤ δ*(|I|+1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self I]) hδ.le
      _ = ε := by dsimp only [δ]; field_simp
  obtain ⟨R,hR,hM⟩ := eventual_box_majorant hbox hδ
  have hK : 0 ≤ K := by norm_num [K]
  obtain ⟨hint, hlim⟩ := hgeom (K+δ) R (by positivity) hR
  have hlog : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlt : (K+δ)/2*I*log 2 < (K+δ)/2*I*log 2 + ε*log 2/2 := lt_add_of_pos_right _ (by positivity)
  have hclose := (tendsto_order.1 hlim).2 _ hlt
  filter_upwards [hM,hint,hclose] with n hn hi hc
  have he : 0 < boundary n := by unfold boundary; positivity
  have h := mass_sub_le_box_integral he (boundary_le_succ n) (sieveMajorant (K+δ) R) hn hi
  change mass (boundary (n+1)) - mass (boundary n) ≤ ((7/2:ℝ)*(11011/16384)*I+ε)*log 2
  refine h.trans (hc.le.trans ?_)
  have hbound := mul_le_mul_of_nonneg_right hδI hlog.le
  dsimp only [K] at *
  linarith only [hbound]


/-- At the fixed distribution level 73/128, one post-sieve leading coefficient is enough.
An allowance of 1/1000 in the leading box coefficient still leaves a strict shell margin. -/
theorem orderedShell_of_fixed_short_boxes {R : ℝ} (hR : 0 ≤ R)
    (hbox : SievedShortBoxEstimate ((4/(73/128 : ℝ))*(11011/16384)+1/1000) R)
    (hgeom : WindowQuadrature) : OrderedShellEstimate := by
  let K : ℝ := (4/(73/128 : ℝ))*(11011/16384)+1/1000
  have hK : 0 ≤ K := by norm_num [K]
  have hmargin : K/2*(133/1280) < (49/200 : ℝ) := by norm_num [K]
  have hI := mul_le_mul_of_nonneg_left angular_integral_bound (by positivity : 0 ≤ K/2)
  have hlog : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨hint,hlim⟩ := hgeom K R hK hR
  have hclose := (tendsto_order.1 hlim).2 _ (mul_lt_mul_of_pos_right (hI.trans_lt hmargin) hlog)
  filter_upwards [eventual_majorant_of_short_boxes hbox,hint,hclose] with n hM hi hc
  have he : 0 < boundary n := by unfold boundary; positivity
  exact (mass_sub_le_box_integral he (boundary_le_succ n) (sieveMajorant K R) hM hi).trans hc.le

theorem h2_of_fixed_short_boxes {R : ℝ} (hR : 0 ≤ R)
    (hbox : SievedShortBoxEstimate ((4/(73/128 : ℝ))*(11011/16384)+1/1000) R)
    (hgeom : WindowQuadrature) : OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_ordered_shells (orderedShell_of_fixed_short_boxes hR hbox hgeom)

end TwinH2.BoxSum
