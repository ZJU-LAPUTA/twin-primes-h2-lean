import H2QFinish

/-! A general strict-quarter shell margin. This is a separate extension of the
proved quadrature theorem; none of the 73/128 endpoints are changed. -/

open Finset Real Set Filter MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

private theorem quarter_mass_mono : Monotone mass := by
  intro X Y hXY
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans hXY⟩,hp.2⟩
  · intro p hp _
    have h32 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    exact mul_nonneg (div_nonneg (Real.log_nonneg h1) (by positivity)) (by norm_num)

private theorem quarter_boundary_mono : Monotone boundary := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem quarter_loglog_boundary (n : ℕ) :
    log (log (boundary n : ℝ)) = (n : ℝ)*log 2 + log (log 2) := by
  have h : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  simp only [boundary, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [Real.log_mul (by positivity) h.ne', Real.log_pow]

private theorem quarter_bracket {X : ℕ} (hx : 2 ≤ X) :
    ∃ n, boundary n ≤ X ∧ X < boundary (n+1) := by
  obtain ⟨k,hk,hxk⟩ := exists_nat_pow_near (show 1 ≤ X by omega) (by decide : 1 < (2:ℕ))
  have hk1 : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hxk
    omega
  obtain ⟨n,hn,hkn⟩ := exists_nat_pow_near hk1 (by decide : 1 < (2:ℕ))
  exact ⟨n,(Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hk,
    hxk.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩

/-- Any nonnegative shell coefficient strictly below one quarter suffices. -/
theorem h2_of_shell_coefficient {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1/4)
    (hs : ∀ᶠ n : ℕ in atTop,
      mass (boundary (n+1)) - mass (boundary n) ≤ κ*log 2) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hs
  let d : ℝ := κ*log 2
  have hlog2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have accum (n : ℕ) (hn : N ≤ n) :
      mass (boundary n) ≤ mass (boundary N)+(n:ℝ)*d := by
    induction n, hn using Nat.le_induction with
    | base => simpa using (mul_nonneg (Nat.cast_nonneg N) hd)
    | succ k hk ih =>
      have hstep : mass (boundary (k+1))-mass (boundary k) ≤ d := hN k hk
      push_cast
      linarith
  let C := mass (boundary N)+κ*(log 2-log (log 2))
  have hgap : 0 < (1/4:ℝ)-κ := sub_pos.mpr hκ1
  have divg : Tendsto (fun X : ℕ => log (log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold OMA.R_TwinPrimes_twin_primes_R2.H2
  filter_upwards [eventually_ge_atTop (boundary N),eventually_ge_atTop (2:ℕ),
    divg.eventually_ge_atTop (C/((1/4:ℝ)-κ))] with X hNX hx hC
  suffices hXm : mass X ≤ (1/4:ℝ)*log (log (X:ℝ)) by
    dsimp only
    refine le_trans (le_of_eq ?_) hXm
    unfold mass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => site_iff_ordered p
  obtain ⟨n,hlo,hhi⟩ := quarter_bracket hx
  have hNk : N ≤ n+1 := by
    by_contra! hn
    exact (not_le_of_gt hhi) ((quarter_boundary_mono hn.le).trans hNX)
  have hb2 : 2 ≤ boundary n := quarter_boundary_mono (Nat.zero_le n)
  have hb1 : 1 < (boundary n : ℝ) := by exact_mod_cast (by omega : 1 < boundary n)
  have hlog := Real.log_le_log (Real.log_pos hb1)
    (Real.log_le_log (by positivity : 0 < (boundary n:ℝ))
      (by exact_mod_cast hlo : (boundary n:ℝ) ≤ (X:ℝ)))
  rw [quarter_loglog_boundary] at hlog
  have hsum := (quarter_mass_mono hhi.le).trans (accum (n+1) hNk)
  have hκlog := mul_le_mul_of_nonneg_left hlog hκ0
  have hC' : C ≤ ((1/4:ℝ)-κ)*log (log (X:ℝ)) := by
    simpa only [mul_comm] using (div_le_iff₀ hgap).1 hC
  calc
    mass X ≤ mass (boundary N)+((n+1:ℕ):ℝ)*d := hsum
    _ = κ*((n:ℝ)*log 2+log (log 2))+C := by
      dsimp [d,C]
      push_cast
      ring
    _ ≤ κ*log (log (X:ℝ))+C := add_le_add hκlog (le_refl C)
    _ ≤ κ*log (log (X:ℝ))+((1/4:ℝ)-κ)*log (log (X:ℝ)) :=
      add_le_add (le_refl _) hC'
    _ = (1/4:ℝ)*log (log (X:ℝ)) := by ring

/-- The already proved quadrature needs only this rational strict margin. -/
theorem h2_of_short_boxes_quarter_margin {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hmargin : K/2*(133/1280) < (1/4:ℝ))
    (hbox : SievedShortBoxEstimate K R) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  let κ : ℝ := (K/2*(133/1280)+1/4)/2
  have hB0 : 0 ≤ K/2*(133/1280:ℝ) := by positivity
  have hκ0 : 0 ≤ κ := by dsimp [κ]; positivity
  have hκ1 : κ < 1/4 := by dsimp [κ]; linarith
  have hBκ : K/2*(133/1280:ℝ) < κ := by dsimp [κ]; linarith
  have hI := mul_le_mul_of_nonneg_left angular_integral_bound (by positivity : 0 ≤ K/2)
  have hlog : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  obtain ⟨hint,hlim⟩ := windowQuadrature_proved K R hK hR
  have hclose := (tendsto_order.1 hlim).2 _
    (mul_lt_mul_of_pos_right (hI.trans_lt hBκ) hlog)
  apply h2_of_shell_coefficient hκ0 hκ1
  filter_upwards [eventual_majorant_of_short_boxes hbox,hint,hclose] with n hM hi hc
  have he : 0 < boundary n := by unfold boundary; positivity
  exact (mass_sub_le_box_integral he (quarter_boundary_mono (Nat.le_succ n))
    (sieveMajorant K R) hM hi).trans hc.le

/-- A separate candidate post-sieve coefficient; no 11/20 distribution is asserted. -/
noncomputable def tight55BoxCoefficient : ℝ := (4/(11/20:ℝ))*(661/1000)+1/1000

theorem tight55_margin :
    tight55BoxCoefficient/2*(133/1280) < (2499/10000:ℝ) ∧
      (2499/10000:ℝ) < 1/4 := by
  norm_num [tight55BoxCoefficient]

theorem h2_of_tight55_short_boxes {R : ℝ} (hR : 0 ≤ R)
    (hbox : SievedShortBoxEstimate tight55BoxCoefficient R) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_short_boxes_quarter_margin (by norm_num [tight55BoxCoefficient]) hR
    (tight55_margin.1.trans tight55_margin.2) hbox

end TwinH2.BoxSum

#print axioms TwinH2.BoxSum.h2_of_short_boxes_quarter_margin
#print axioms TwinH2.BoxSum.h2_of_tight55_short_boxes
