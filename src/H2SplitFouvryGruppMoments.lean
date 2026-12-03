import H2SplitFouvryGruppInputs
import H2QPrimeDensity
import H2PrimeMasks

/-! The fourth-moment and norm-normalized Siegel–Walfisz assumptions of
Bombieri–Friedlander–Iwaniec for the literal full dyadic short-prime box. -/

noncomputable section
open Filter Finset Real
open scoped BigOperators Classical Topology
open LiLiuPrereqBuchstab TwinH2.PrimeConditions

namespace TwinH2.Dispersion

theorem fg_dyadic_prime_lower :
    ∀ᶠ N : ℝ in atTop, N/(4*log N) ≤ ((boxPrimes N).card:ℝ) := by
  have he := tendsto_primeErrorEnvelope.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/16))
  filter_upwards [he,eventually_ge_atTop primeErrorStart,
    tendsto_log_atTop.eventually_ge_atTop (4*log 2),eventually_ge_atTop (2:ℝ)] with N he hstart hlog hN
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < log N := log_pos (by linarith)
  have hL2 : 0 < log (2*N) := log_pos (by linarith)
  have h2L : log (2*N) ≤ (5/4)*log N := by rw [log_mul (by norm_num) hN0.ne']; linarith
  have h0 := (abs_le.mp (primePi_error_le hstart (le_refl N))).2
  have h1 := (abs_le.mp (primePi_error_le hstart (show N≤2*N by linarith))).1
  have hm1 := mul_le_mul_of_nonneg_right he.le (show 0 ≤ N/log N by positivity)
  have hm2 := mul_le_mul_of_nonneg_right he.le (show 0 ≤ (2*N)/log (2*N) by positivity)
  have hr : (8/5)*(N/log N) ≤ 2*N/log (2*N) := by
    calc
      _ = (2*N)/((5/4)*log N) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hL2 h2L
  rw [boxPrimes_card_eq_primePi hN0.le,show N/(4*log N)=(1/4)*(N/log N) by ring]
  linarith only [h0,h1,hm1,hm2,hr,div_nonneg hN0.le hL0.le]

theorem fg_prime_count_lower_power {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, N^(1-ε) ≤ ((boxPrimes N).card:ℝ) := by
  have he := (isLittleO_log_rpow_rpow_atTop (1:ℝ) hε).bound (by norm_num : (0:ℝ)<1/4)
  filter_upwards [fg_dyadic_prime_lower,he,eventually_ge_atTop (2:ℝ)] with N hl hp hN
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < log N := log_pos (by linarith)
  have hb : log N ≤ (1/4)*N^ε := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg hL0.le,
      abs_of_nonneg (Real.rpow_nonneg hN0.le ε)] using hp
  apply le_trans _ hl
  apply (le_div_iff₀ (show 0<4*log N by positivity)).mpr
  calc
    _ ≤ N^(1-ε)*N^ε := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN0.le _)
    _ = N := by rw [← Real.rpow_add hN0,sub_add_cancel,Real.rpow_one]

private theorem fg_prime_moment_eq (N : ℝ) {j : ℕ} (hj : 0 < j) :
    (∑ n ∈ Icc 1 ⌊2*N⌋₊, ‖TwinH2.CharacterBilinear.setCoefficient (boxPrimes N) n‖^j) =
      ((boxPrimes N).card:ℝ) := by
  let S := Icc 1 ⌊2*N⌋₊
  have hsub : boxPrimes N ⊆ S := filter_subset _ _
  have hh : S.filter (fun n => n ∈ boxPrimes N) = boxPrimes N := by
    ext n
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hsub h,h⟩⟩
  calc
    _ = ∑ n ∈ S, if n ∈ boxPrimes N then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro n _
      by_cases hn : n ∈ boxPrimes N <;> simp [TwinH2.CharacterBilinear.setCoefficient,hn,hj.ne']
    _ = _ := by rw [sum_boole,hh]

theorem fg_prime_fourth_moment {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop,
      N^(1-ε)*(∑ n ∈ Icc 1 ⌊2*N⌋₊, ‖TwinH2.CharacterBilinear.setCoefficient (boxPrimes N) n‖^4) ≤
        (∑ n ∈ Icc 1 ⌊2*N⌋₊, ‖TwinH2.CharacterBilinear.setCoefficient (boxPrimes N) n‖^2)^2 := by
  filter_upwards [fg_prime_count_lower_power hε] with N hN
  rw [fg_prime_moment_eq N (by norm_num : 0<4),fg_prime_moment_eq N (by norm_num : 0<2),pow_two]
  exact mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg _)

theorem fg_prime_sw_norm_form (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ k d : ℕ, 0<k → 0<d → ∀ h : ℕ, h.Coprime k →
      let P := boxPrimes N
      |((P.filter fun p => p.Coprime d ∧ p%k=h%k).card:ℝ) -
       ((P.filter fun p => p.Coprime (d*k)).card:ℝ)/k.totient| ≤
        C*sqrt (P.card:ℝ)*sqrt N*(d.divisors.card:ℝ)/(log N)^B := by
  obtain ⟨C,hC,he⟩ := fg_prime_siegel_walfisz_24 (B+1)
  refine ⟨8*C,by positivity,?_⟩
  filter_upwards [he,fg_dyadic_prime_lower,eventually_ge_atTop (2:ℝ)] with N hsw hl hN
  have hN0 : 0 < N := by linarith
  have hL0 : 0 < log N := log_pos (by linarith)
  have hlog2 := Real.log_le_log hN0 (show N≤2*N by linarith)
  let P := boxPrimes N
  have hcap : (P.card:ℝ) ≤ 2*N := by
    have h : P.card ≤ ⌊2*N⌋₊ := by
      simpa using card_le_card (show P ⊆ Icc 1 ⌊2*N⌋₊ from filter_subset _ _)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hs : sqrt (P.card:ℝ) ≤ 2*sqrt N := by
    rw [show (2:ℝ) = sqrt 4 by norm_num,← Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hp : (P.card:ℝ) ≤ 2*sqrt (P.card:ℝ)*sqrt N := by
    calc
      _ = sqrt (P.card:ℝ)*sqrt (P.card:ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ sqrt (P.card:ℝ)*(2*sqrt N) := mul_le_mul_of_nonneg_left hs (sqrt_nonneg _)
      _ = _ := by ring
  have hn : N/log N ≤ 8*sqrt (P.card:ℝ)*sqrt N := by
    have h := (div_le_iff₀ (show 0<4*log N by positivity)).mp hl
    apply (div_le_iff₀ hL0).mpr
    change N ≤ (P.card:ℝ)*(4*log N) at h
    nlinarith only [h,mul_le_mul_of_nonneg_right hp hL0.le]
  intro k d hk hd h hh
  have hw := hsw N (2*N) le_rfl (by linarith) le_rfl k d hk hd h hh
  rw [← boxPrimes_eq_shortPrimeInterval hN0.le] at hw
  apply le_trans hw
  calc
    _ ≤ C*N*d.divisors.card/(log N)^(B+1) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 _) (pow_le_pow_left₀ hL0.le hlog2 _)
    _ = (C*d.divisors.card)*(N/log N)/(log N)^B := by rw [pow_succ]; ring
    _ ≤ (C*d.divisors.card)*(8*sqrt (P.card:ℝ)*sqrt N)/(log N)^B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (pow_nonneg hL0.le _)
    _ = _ := by dsimp only [P]; ring

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_prime_fourth_moment
#print axioms TwinH2.Dispersion.fg_prime_sw_norm_form
