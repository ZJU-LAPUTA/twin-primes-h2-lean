import H2SplitFouvryGruppRotation
import H2SplitFouvryGruppMoments

/-! Coefficient hypotheses of BFI on the rotated physical H2 boxes. -/

noncomputable section
open Real Finset Filter
open scoped BigOperators Topology Classical
open TwinH2.PrimeConditions

namespace TwinH2.Dispersion

/-- After switching the designated prime, the other two boxes are disjoint.
Their ordered product coefficient is bounded by one, uniformly. -/
theorem fg_rotated_long_unit :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ m : ℕ, ‖primePairCoefficient (Y^a) (Y^(max b c)) m‖ ≤ 1 := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with Y hgap hY
  intro a b c hang m
  have hY0 := zero_lt_one.trans_le hY
  have he : a+1/10 ≤ max b c := by linarith [hang.2.1,hang.2.2.1,le_max_left b c]
  have hsep : 2*Y^a ≤ Y^(max b c) := by
    calc
      _ ≤ Y^(1/10:ℝ)*Y^a := mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hY0.le _)
      _ = Y^(a+1/10) := by rw [← Real.rpow_add hY0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY he
  exact primePairCoefficient_norm_le_one (Real.rpow_nonneg hY0.le _) (Real.rpow_nonneg hY0.le _) hsep m

/-- BFI (A2), with the actual rounded size N used in log(2N) and its
square-root normalization, ahead of every box angle, modulus and auxiliary d. -/
theorem fg_rotated_bfi_A2 (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let t := Y^(min b c)
      let N := (fgBase t:ℝ)
      let P := boxPrimes t
      ∀ k d : ℕ, 0<k → 0<d → ∀ h : ℕ, h.Coprime k →
      |((P.filter fun p => p.Coprime d ∧ p%k=h%k).card:ℝ) -
       ((P.filter fun p => p.Coprime (d*k)).card:ℝ)/k.totient| ≤
         C*sqrt (P.card:ℝ)*sqrt N*(d.divisors.card:ℝ)/(log (2*N))^B := by
  obtain ⟨C,hC,hs⟩ := fg_prime_sw_norm_form B
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  refine ⟨3^B*C,by positivity,?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ)<39/100)).eventually_ge_atTop (max T 2),
    eventually_ge_atTop (2:ℝ)] with Y hy hY
  intro a b c hang
  let t := Y^(min b c)
  let N : ℝ := fgBase t
  let P := boxPrimes t
  have hY1 : 1 ≤ Y := by linarith
  have ht0 : max T 2 ≤ t := hy.trans (Real.rpow_le_rpow_of_exponent_le hY1 (fg_min_long_data hang).1)
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht0
  have ht : 0<t := by linarith
  have hbase := fgBase_bounds (show 1 ≤ t by linarith)
  have hNlo : t ≤ N := hbase.1.le
  have hNhi : N ≤ 2*t := hbase.2
  have hN : 0<N := ht.trans_le hNlo
  have hL : 0 < log t := log_pos (by linarith)
  have hL2 : 0 < log (2*N) := log_pos (by linarith)
  have hlog : log (2*N) ≤ 3*log t := by
    have h1 := log_le_log (show 0<2*N by positivity) (show 2*N≤2*(2*t) by linarith)
    rw [log_mul (by norm_num) (mul_pos (by norm_num) ht).ne',log_mul (by norm_num) ht.ne'] at h1
    linarith only [h1,log_le_log (by norm_num : (0:ℝ)<2) ht2]
  dsimp only
  intro k d hk hd h hh
  have hsw := hT t ((le_max_left _ _).trans ht0) k d hk hd h hh
  apply le_trans hsw
  change C*sqrt (P.card:ℝ)*sqrt t*d.divisors.card/(log t)^B ≤
    (3^B*C)*sqrt (P.card:ℝ)*sqrt N*d.divisors.card/(log (2*N))^B
  calc
    _ ≤ C*sqrt (P.card:ℝ)*sqrt N*d.divisors.card/(log t)^B := by gcongr
    _ = (3^B*C)*sqrt (P.card:ℝ)*sqrt N*d.divisors.card/(3*log t)^B := by rw [mul_pow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hL2 B)
      (pow_le_pow_left₀ hL2.le hlog B)

/-- A rotated short prime has no prime divisor below the roughness
threshold of Fouvry–Grupp, uniformly for either BFI or FG scaling. -/
theorem fg_rotated_prime_rough :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ X : ℝ, Y ≤ X → X ≤ 16*Y → ∀ n ∈ boxPrimes (Y^(min b c)),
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
  have hs : sqrt (log X) ≤ (39/100)*log Y := by
    nlinarith only [Real.sq_sqrt hL,hh,hlog16,hlarge,
      mul_nonneg (show 0 ≤ log Y-300 by linarith) (show (0:ℝ) ≤ log Y by linarith),sqrt_nonneg (log X)]
  have hr : (log X)^(1/4:ℝ) ≤ sqrt (log X) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  obtain ⟨hnp,hnlow,_⟩ := mem_boxPrimes_data (Real.rpow_nonneg hY0.le _) hn
  refine ⟨hnp.squarefree,?_⟩
  intro p hp hpn
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hnp).mp hpn
  apply lt_of_le_of_lt _ hnlow
  rw [← Real.exp_log (Real.rpow_pos_of_pos hY0 (min b c)), Real.log_rpow hY0]
  exact Real.exp_le_exp.mpr (hr.trans (hs.trans (mul_le_mul_of_nonneg_right (fg_min_long_data hang).1 (by linarith))))

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_rotated_long_unit
#print axioms TwinH2.Dispersion.fg_rotated_bfi_A2
#print axioms TwinH2.Dispersion.fg_rotated_prime_rough
