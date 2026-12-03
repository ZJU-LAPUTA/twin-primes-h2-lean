import H2SplitFouvryGruppRanges
import H2PSmallSW
import H2LinnikIdentity

/-! The prime coefficient in Fouvry–Grupp (2.4), the rough support, and the
conversion from actual H2 dyadic scales to the two size ranges of Lemma 5. -/

noncomputable section
open Filter Finset Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions

namespace TwinH2.Dispersion

private theorem auxiliary_prime_counts (P : Finset ℕ) (k d h : ℕ) :
    (∑ p ∈ P.filter (fun p => p.Coprime d), classDefect k h p) =
      (((P.filter fun p => p.Coprime d ∧ p%k=h%k).card:ℝ) -
       ((P.filter fun p => p.Coprime (d*k)).card:ℝ)/k.totient) := by
  simp only [classDefect,sum_sub_distrib,← sum_div,sum_boole,filter_filter,Nat.coprime_mul_iff_right]

/-- Equation (2.4) for primes on any subinterval of a dyadic interval, with
the auxiliary integer and the progression modulus both unrestricted. -/
theorem fg_prime_siegel_walfisz_24 (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ u v : ℝ, N ≤ u → u ≤ v → v ≤ 2*N →
      ∀ k d : ℕ, 0 < k → 0 < d → ∀ h : ℕ, h.Coprime k →
      let P := shortPrimeInterval u v
      |((P.filter fun p => p.Coprime d ∧ p%k=h%k).card:ℝ) -
       ((P.filter fun p => p.Coprime (d*k)).card:ℝ)/k.totient| ≤
        C*N*(d.divisors.card:ℝ)/(log (2*N))^B := by
  obtain ⟨C,hC,hs⟩ := prime_interval_siegelWalfisz_any_power (B:ℝ)
  refine ⟨2^B*C,by positivity,?_⟩
  filter_upwards [hs,eventually_ge_atTop (2:ℝ)] with N hsw hN
  intro u v hu huv hv k d hk hd h hh
  dsimp only
  rw [← auxiliary_prime_counts]
  have hpos : 0 < N := by linarith
  have hlog : 0 < log N := log_pos (by linarith)
  have h2 : 0 < log (2*N) := log_pos (by linarith)
  have hbound : log (2*N) ≤ 2*log N := by
    rw [log_mul (by norm_num) hpos.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) hN]
  calc
    _ ≤ C*N*(d.divisors.card:ℝ)/(log N)^B := by
      simpa only [Real.rpow_natCast] using hsw u v hu huv hv k d hk hd h hh
    _ = (2^B*C)*N*(d.divisors.card:ℝ)/(2*log N)^B := by rw [mul_pow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos h2 B)
      (pow_le_pow_left₀ h2.le hbound B)

/-- All short-prime coefficients are supported on squarefree integers with no
prime divisor below the roughness threshold in Lemma 5 (ii). -/
theorem fg_short_prime_rough :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ X : ℝ, Y ≤ X → X ≤ 16*Y → ∀ n ∈ boxPrimes (Y^a),
      Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → exp ((log X)^(1/4:ℝ)) < p := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 300,eventually_ge_atTop (16:ℝ)]
    with Y hlarge hY
  intro a b c hang X hX hX' n hn
  have hY0 : 0 < Y := by linarith
  have hlogX := log_le_log hY0 hX
  have hlog16 := log_le_log (by norm_num : (0:ℝ)<16) hY
  have hh := log_le_log (hY0.trans_le hX) hX'
  rw [log_mul (by norm_num) hY0.ne'] at hh
  have hL : 0 ≤ log X := by linarith
  have hs := Real.sq_sqrt hL
  have hs' : sqrt (log X) ≤ (9/100)*log Y := by
    nlinarith only [hs,hh,hlog16,hlarge,
      mul_nonneg (show 0 ≤ log Y-300 by linarith) (show (0:ℝ) ≤ log Y by linarith),
      sqrt_nonneg (log X)]
  have hr : (log X)^(1/4:ℝ) ≤ sqrt (log X) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨hnp,hnlow,_⟩ := mem_boxPrimes_data (Real.rpow_nonneg hY0.le a) hn
  refine ⟨hnp.squarefree,?_⟩
  intro p hp hpn
  have hp' : p=n := (Nat.prime_dvd_prime_iff_eq hp hnp).mp hpn
  subst p
  apply lt_of_le_of_lt _ hnlow
  rw [← Real.exp_log (Real.rpow_pos_of_pos hY0 a),Real.log_rpow hY0]
  exact Real.exp_le_exp.mpr (hr.trans (hs'.trans (mul_le_mul_of_nonneg_right hang.1 (by linarith))))

/-- Every dyadic subblock on the chosen factor axes satisfies (C.2) or (C.4)
on the paper's own scale X, allowing for a factor of two on each axis. -/
theorem fg_physical_subrectangle_ranges :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ X N R S : ℝ, Y ≤ X → X ≤ 16*Y → Y^a ≤ N → N ≤ 2*Y^a →
      0 < R → R ≤ 2*Y^(544/1000-a) → 0 < S → S ≤ 2*Y^(a-3/1000) →
      fgC2 (log N/log X) (log R/log X) (log S/log X) (1/10000) ∨
        fgC4 (log N/log X) (log R/log X) (log S/log X) (1/10000) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1000*log 16),
    eventually_ge_atTop (16:ℝ)] with Y hlarge hY
  intro a b c hang X N R S hX hX' hN hN' hR hR' hS hS'
  have hY0 : 0 < Y := by linarith
  have hX0 : 0 < X := hY0.trans_le hX
  have hLX : 0 < log X := log_pos (by linarith)
  have hYlog := log_le_log hY0 hX
  have hadd := log_le_log hX0 hX'
  rw [log_mul (by norm_num) hY0.ne'] at hadd
  have hl2 : log (2:ℝ) ≤ log 16 := log_le_log (by norm_num) (by norm_num)
  have hscale {T e : ℝ} (hT : 0 < T) (he : 0 ≤ e) (ht : T ≤ 2*Y^e) :
      log T/log X ≤ e+1/1000 := by
    have ht' := log_le_log hT ht
    rw [log_mul (by norm_num) (Real.rpow_pos_of_pos hY0 e).ne',Real.log_rpow hY0] at ht'
    apply (div_le_iff₀ hLX).mpr
    linarith only [ht',hl2,hlarge,hYlog,mul_le_mul_of_nonneg_left hYlog he]
  have ha := hang.1
  have hA := hang.2.1
  have hv : |log N/log X-a| ≤ 1/1000 := by
    rw [abs_le]
    refine ⟨?_,by linarith only [hscale ((Real.rpow_pos_of_pos hY0 a).trans_le hN) (by linarith : 0≤a) hN']⟩
    have hn := log_le_log (Real.rpow_pos_of_pos hY0 a) hN
    rw [Real.log_rpow hY0] at hn
    have ha1 : a ≤ 1 := by linarith
    have hlog16 : 0 ≤ log (16:ℝ) := log_nonneg (by norm_num)
    have hsmall : a-1/1000 ≤ log N/log X := by
      apply (le_div_iff₀ hLX).mpr
      linarith only [hn,hadd,hlarge,hYlog,mul_le_mul_of_nonneg_left hadd (show 0≤a by linarith),
        mul_le_mul_of_nonneg_right ha1 hlog16]
    linarith only [hsmall]
  apply fg_c2_or_c4_all_subrectangles hang hv
  · linarith only [hscale hR (by linarith : 0 ≤ 544/1000-a) hR']
  · linarith only [hscale hS (by linarith : 0 ≤ a-3/1000) hS']

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_prime_siegel_walfisz_24
#print axioms TwinH2.Dispersion.fg_short_prime_rough
#print axioms TwinH2.Dispersion.fg_physical_subrectangle_ranges
