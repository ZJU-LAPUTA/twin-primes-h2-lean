import H2SplitDistributionOffDiagonal
import H2SplitDistributionStrong

/-! The original strong-box signed sum on a short difference or large gcd. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

private theorem tau_bound {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → (k.divisors.card : ℝ) ≤ C*(k:ℝ)^e := by
  obtain ⟨C,hC,h⟩ := divisors_completion_loss he
  refine ⟨C,hC,fun k hk => ?_⟩
  have hl := log_nonneg (show (1:ℝ)≤k by exact_mod_cast hk)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*log k)).trans (h k hk)

private theorem harmonic_weights {e : ℝ} (he : 0 < e) :
    ∀ᶠ Y : ℝ in atTop, ∀ R S : ℕ, 1 ≤ R → 1 ≤ S → (R:ℝ) ≤ Y → (S:ℝ) ≤ Y →
      (1+log (R:ℝ))*(1+log (S:ℝ))^3 ≤ 16*Y^e := by
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ) he).bound zero_lt_one
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with Y hY hExp
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hExp
  have hL : 1 ≤ log Y := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hExp
  have hp : (log Y)^4 ≤ Y^e := by
    norm_cast at hY
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (log Y)^4),
      abs_of_nonneg (Real.rpow_nonneg hY0.le _),one_mul] using hY
  intro R S hR hS hRY hSY
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hs' : (1:ℝ) ≤ S := by exact_mod_cast hS
  have hr := Real.log_le_log (by linarith : 0 < (R:ℝ)) hRY
  have hs := Real.log_le_log (by linarith : 0 < (S:ℝ)) hSY
  have hsn := Real.log_nonneg hs'
  calc
    _ ≤ (2*log Y)*(2*log Y)^3 := mul_le_mul (by linarith)
      (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) (by linarith)
    _ = 16*(log Y)^4 := by ring
    _ ≤ _ := by gcongr

/-- Both signs of the actual short-prime difference, both original modulus
masks and arbitrary bounded complex weights. At any fixed power separation
B/G ≤ N Y^(−η), the contribution pays the full log^62 budget. -/
theorem strong_band_log62 {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ, 1/10 ≤ a → a ≤ 14/100 → ∀ M : ℝ,
      Y^(1-a) ≤ M → M ≤ 2*Y^(1-a) → ∀ B G : ℕ, 0 < G →
      (↑(B/G) : ℝ) ≤ Y^(a-η) → ∀ g : ℕ → ℂ,
      (∀ s ∈ Icc 1 ⌊Y^(468/1000:ℝ)⌋₊, ‖g s‖ ≤ 1) → ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖strictBandSigned (TwinH2.boxPrimes (Y^a)) (strongHighModuli Y)
        ⌊Y^(97/1000:ℝ)⌋₊ ⌊Y^(468/1000:ℝ)⌋₊ B G g keep M‖ ≤ Y^(1+a)/(log Y)^62 := by
  let e := η/8
  have he : 0 < e := by dsimp [e]; positivity
  have he' : 0 < 4*e := by positivity
  obtain ⟨C,hC,hτ⟩ := tau_bound he
  let K := 4*(10*(C*(16:ℝ)^e)^4+32*|dyadicCutoffMass|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp := power_gap_log_saving (ε := η/2) (K := K) (by positivity) hK 62
  filter_upwards [hp,harmonic_weights he',
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop 2,
    eventually_ge_atTop (Real.exp 1)] with Y hpay hlog hshort hExp
  have hY : 1 ≤ Y := (le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1))).trans hExp
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hL : 1 ≤ log Y := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hExp
  intro a ha hA M hM₁ hM₂ B G hG hBG g hg keep
  let R := ⌊Y^(97/1000:ℝ)⌋₊
  let S := ⌊Y^(468/1000:ℝ)⌋₊
  let T := ⌊C*(16*Y)^e⌋₊
  have hfloor (v : ℝ) (hv : 0 ≤ v) (hV : v ≤ 1) :
      1 ≤ ⌊Y^v⌋₊ ∧ (⌊Y^v⌋₊:ℝ) ≤ Y := by
    refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow hY hv),?_⟩
    exact (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY hV)
  have hr := hfloor (97/1000) (by norm_num) (by norm_num)
  have hs := hfloor (468/1000) (by norm_num) (by norm_num)
  have hlog' := hlog R S hr.1 hs.1 hr.2 hs.2
  have hM := (Real.rpow_pos_of_pos hY0 (1-a)).trans_le hM₁
  have hsupport := strong_support hY ha hA hshort hM₁ hM₂
  have hT (m : ℕ) (hm : m ∈ dyadicCutoffNatSupport M) (hmn : m ≠ 0)
      (n : ℕ) (hn : n ∈ TwinH2.boxPrimes (Y^a)) : (m*n-2).divisors.card ≤ T := by
    have hh := hsupport.1 n hn
    have hmn' := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hmn)
    have hp' := hsupport.2.1 n hn m hm
    apply Nat.le_floor
    apply (hτ _ (by omega : 0 < m*n-2)).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) ((by exact_mod_cast Nat.sub_le (m*n) 2 :
      ((m*n-2 : ℕ) : ℝ) ≤ ((m*n : ℕ) : ℝ)).trans hp') he.le
  have hTpow : (T:ℝ)^4 ≤ (C*(16:ℝ)^e)^4*Y^(4*e) := by
    calc
      _ ≤ (C*(16*Y)^e)^4 := pow_le_pow_left₀ (Nat.cast_nonneg T) (Nat.floor_le (by positivity)) 4
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤16) hY0.le]
        rw [show C*(16^e*Y^e)=(C*16^e)*Y^e by ring,mul_pow,← Real.rpow_mul_natCast hY0.le]
        congr 2
        norm_num [mul_comm e (4:ℝ)]
  have hP := TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg hY0.le a)
  have hlR := Real.log_nonneg (show (1:ℝ)≤R by exact_mod_cast hr.1)
  have hlS := Real.log_nonneg (show (1:ℝ)≤S by exact_mod_cast hs.1)
  have hzero : (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3 ≤
      ((2*Y^(1-a))*|dyadicCutoffMass|)*(16*Y^(4*e)) := by
    rw [mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hM₂ (abs_nonneg _)) hlog' (by positivity) (by positivity)
  have hphys : ((dyadicCutoffNatSupport M).card:ℝ)*(T:ℝ)^4 ≤
      (10*Y^(1-a))*((C*(16:ℝ)^e)^4*Y^(4*e)) := mul_le_mul hsupport.2.2 hTpow (by positivity) (by positivity)
  have htotal := strictBandSigned_le (TwinH2.boxPrimes (Y^a)) (strongHighModuli Y) R S B G T hG
    g keep M hM hsupport.1 (strongHighModuli_odd Y) hg hT
  have hpower : Y^a*Y^(a-η)*Y^(1-a)*Y^(4*e)=Y^(1+a-η/2) := by
    rw [← Real.rpow_add hY0,← Real.rpow_add hY0,← Real.rpow_add hY0]
    congr 1; dsimp only [e]; ring
  calc
    _ ≤ 2*((2*Y^a)*Y^(a-η)*((10*Y^(1-a))*((C*(16:ℝ)^e)^4*Y^(4*e))+
        ((2*Y^(1-a))*|dyadicCutoffMass|)*(16*Y^(4*e)))) := by
      apply htotal.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (mul_le_mul hP hBG (Nat.cast_nonneg _) (by positivity))
        (add_le_add hphys hzero) (by positivity) (by positivity)
    _ = K*Y^(1+a-η/2) := by rw [← hpower]; dsimp [K]; ring
    _ ≤ K*Y^(1+a-η/2)*log Y := le_mul_of_one_le_right (by positivity) hL
    _ ≤ _ := hpay a

#print axioms strong_band_log62
end TwinH2.Linnik

