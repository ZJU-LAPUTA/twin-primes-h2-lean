import H2QGenericMassNormalize

/-! A strictly sharper rational angular certificate.  The geometry, window limit,
original H2 statement, and all previously checked endpoints are unchanged. -/

open Finset Real Set Filter MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace TwinH2.BoxSum

private noncomputable def padeLogGap (y : ℝ) : ℝ :=
  (4/3:ℝ)*(y-1)/(y+1)+(y-1/y)/6-log y

private theorem hasDerivAt_padeLogGap {y : ℝ} (hy : 1 ≤ y) :
    HasDerivAt padeLogGap ((y-1)^4/(6*y^2*(y+1)^2)) y := by
  have hy0 : 0 < y := by linarith
  have hyp : 0 < y+1 := by linarith
  have hquot := (((hasDerivAt_id y).sub_const 1).const_mul (4/3:ℝ)).div
    ((hasDerivAt_id y).add_const 1) hyp.ne'
  have hinv := (hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) hy0.ne'
  have hlin := ((hasDerivAt_id y).sub hinv).div_const 6
  have h := (hquot.add hlin).sub (Real.hasDerivAt_log hy0.ne')
  convert h using 1 <;> try rfl
  simp only [id_eq]
  field_simp [hy0.ne',hyp.ne']
  ring

/-- A rational upper approximation with an everywhere nonnegative derivative
error on `[1,∞)`. -/
theorem log_le_pade_upper {y : ℝ} (hy : 1 ≤ y) :
    log y ≤ (4/3:ℝ)*(y-1)/(y+1)+(y-1/y)/6 := by
  have hd : ∀ t ∈ Icc (1:ℝ) y,
      HasDerivAt padeLogGap ((t-1)^4/(6*t^2*(t+1)^2)) t :=
    fun t ht => hasDerivAt_padeLogGap ht.1
  have hm : MonotoneOn padeLogGap (Icc (1:ℝ) y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ => by positivity)
  have h := hm (show (1:ℝ) ∈ Icc 1 y from ⟨le_rfl,hy⟩)
    (show y ∈ Icc 1 y from ⟨hy,le_rfl⟩) hy
  have hz : padeLogGap 1 = 0 := by norm_num [padeLogGap]
  rw [hz] at h
  exact sub_nonneg.mp h

private noncomputable def sharpMajor (s : ℝ) : ℝ :=
  5*(1-5*s)/(4*s*(3-5*s))

private noncomputable def sharpPrimitive (s : ℝ) : ℝ :=
  (5/12:ℝ)*log ((8/5:ℝ)*(s*(3-5*s)^2))

private theorem sharp_log_le_symmetric {y : ℝ} (hy : 1 ≤ y) :
    log y ≤ (y-y⁻¹)/2 := by
  have hp : 0 < y := by linarith
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hy)
  simpa only [Real.sinh_eq,Real.exp_neg,Real.exp_log hp] using h

private theorem sharp_density_le {s : ℝ} (hs : s ∈ Icc (1/10:ℝ) (1/5)) :
    angularDensity s ≤ sharpMajor s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have h1 : 0 < 1-s := by linarith [hs.2]
  have h3 : 0 < 3-5*s := by linarith [hs.2]
  have hy : 1 ≤ (3-5*s)/2 := by linarith [hs.2]
  unfold angularDensity sharpMajor
  calc
    _ ≤ (((3-5*s)/2-((3-5*s)/2)⁻¹)/2)/(s*(1-s)) :=
      div_le_div_of_nonneg_right (sharp_log_le_symmetric hy) (mul_pos hs0 h1).le
    _ = _ := by
      field_simp [ne_of_gt hs0,ne_of_gt h1,ne_of_gt h3]
      ring

private theorem hasDerivAt_sharpPrimitive {s : ℝ}
    (hs : s ∈ Icc (1/10:ℝ) (1/5)) :
    HasDerivAt sharpPrimitive (sharpMajor s) s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have h3 : 0 < 3-5*s := by linarith [hs.2]
  have hlin := (hasDerivAt_const s (3:ℝ)).sub ((hasDerivAt_id s).const_mul (5:ℝ))
  have hp := (((hasDerivAt_id s).mul (hlin.pow 2)).const_mul (8/5:ℝ))
  have hne : (8/5:ℝ)*(s*(3-5*s)^2) ≠ 0 := by positivity
  have h := (hp.log hne).const_mul (5/12:ℝ)
  convert h using 1 <;> try rfl
  change 5*(1-5*s)/(4*s*(3-5*s)) =
    (5/12)*((8/5)*(1*(3-5*s)^2+s*(2*(3-5*s)^(2-1:ℕ)*(0-5*1)))/((8/5)*(s*(3-5*s)^2)))
  field_simp [hs0.ne',h3.ne']
  ring

/-- The original rational majorant, with a sharper exact bound on its endpoint log. -/
theorem angular_integral_bound_sharp :
    (∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s) ≤ 67543/656640 := by
  have hab : (1/10:ℝ) ≤ 1/5 := by norm_num
  have hcont : ContinuousOn angularDensity (uIcc (1/10:ℝ) (1/5)) := by
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : 0 < 1-s := by linarith [hs.2]
    have h3 : 0 < 3-5*s := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold angularDensity
    fun_prop (disch := positivity)
  have hmcont : ContinuousOn sharpMajor (uIcc (1/10:ℝ) (1/5)) := by
    rw [uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h3 : 0 < 3-5*s := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold sharpMajor
    fun_prop (disch := positivity)
  have hd : ∀ s ∈ uIcc (1/10:ℝ) (1/5), HasDerivAt sharpPrimitive (sharpMajor s) s := by
    rw [uIcc_of_le hab]
    exact fun s hs => hasDerivAt_sharpPrimitive hs
  have hmaj := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmcont.intervalIntegrable
  have hl := log_le_pade_upper (y := (32/25:ℝ)) (by norm_num)
  calc
    _ ≤ ∫ s in (1/10:ℝ)..(1/5:ℝ), sharpMajor s :=
      intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hmcont.intervalIntegrable
        (fun _ hs => sharp_density_le hs)
    _ = sharpPrimitive (1/5)-sharpPrimitive (1/10) := hmaj
    _ = (5/12:ℝ)*log (32/25:ℝ) := by norm_num [sharpPrimitive]
    _ ≤ 67543/656640 := by norm_num at hl ⊢; linarith

/-- Any already proved nonnegative angular bound can be used with the completed
window theorem; all constants remain outside the angular and large-scale quantifiers. -/
theorem h2_of_short_boxes_angular_margin {A K R : ℝ}
    (hA : 0 ≤ A) (hI : (∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s) ≤ A)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hmargin : K/2*A < (1/4:ℝ))
    (hbox : SievedShortBoxEstimate K R) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  let κ : ℝ := (K/2*A+1/4)/2
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ1 : κ < 1/4 := by dsimp [κ]; linarith
  have hBκ : K/2*A < κ := by dsimp [κ]; linarith
  have hmul := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ K/2)
  have hlog : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨hint,hlim⟩ := windowQuadrature_proved K R hK hR
  have hclose := (tendsto_order.1 hlim).2 _
    (mul_lt_mul_of_pos_right (hmul.trans_lt hBκ) hlog)
  apply h2_of_shell_coefficient hκ0 hκ1
  filter_upwards [eventual_majorant_of_short_boxes hbox,hint,hclose] with n hM hi hc
  have he : 0 < boundary n := by unfold boundary; positivity
  have hbm : boundary n ≤ boundary (n+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
  exact (mass_sub_le_box_integral he hbm (sieveMajorant K R) hM hi).trans hc.le

theorem h2_of_short_boxes_sharp_margin {K R : ℝ}
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hmargin : K/2*(67543/656640) < (1/4:ℝ))
    (hbox : SievedShortBoxEstimate K R) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_short_boxes_angular_margin (by norm_num) angular_integral_bound_sharp hK hR hmargin hbox

/-- The sole analytic input here is the displayed uniform mass estimate. The sharp
angular certificate, PNT normalization, and original-site conclusion are proved. -/
theorem h2_of_mass_bound_sharp_margin {K₀ R : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₅ : K₀ ≤ 5) (hR : 0 ≤ R)
    (hmargin : (K₀+1/1000)/2*(67543/656640) < (1/4:ℝ))
    (hM : ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      (9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c=1) →
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t-2).Prime)).card : ℝ) ≤
        ((boxTriples Y a b c).card:ℝ)*((K₀+1/10000)/log Y) + R*Y/(log Y)^6) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_short_boxes_sharp_margin (by linarith) hR hmargin
    (sieved_short_box_of_mass_bound_general hK₀ hK₅ hM)

/-- An exact numerical specialization; this does not assert a distribution theorem. -/
theorem sharp5442_margin :
    let K₀ : ℝ := 4*(661/1000)/(5442/10000)
    0 ≤ K₀ ∧ K₀ ≤ 5 ∧ (K₀+1/1000)/2*(67543/656640) < (1/4:ℝ) := by
  norm_num

end TwinH2.BoxSum

#print axioms TwinH2.BoxSum.log_le_pade_upper
#print axioms TwinH2.BoxSum.angular_integral_bound_sharp
#print axioms TwinH2.BoxSum.h2_of_mass_bound_sharp_margin
#print axioms TwinH2.BoxSum.sharp5442_margin
