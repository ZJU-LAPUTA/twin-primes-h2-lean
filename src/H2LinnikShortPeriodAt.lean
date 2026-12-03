import H2LinnikShortPeriod
import H2LinnikSignedNonzeroAt

/-! At a fixed power separation from the smoothing scale the entire
common-q Fourier remainder is bounded. In the fixed split this pays every
pair below level 999/2000, and the indicated gcd layer even at level 541/1000. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

/-- The number and weight of all tuples grow only polynomially in Y.
The smooth cutoff permits the decay order to be chosen after δ. -/
theorem commonWeightedPairSum_short_period_bounded (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ M : ℝ, 0 < M →
      ∀ P D : Finset ℕ, ∀ R S : ℕ,
        (P.card:ℝ) ≤ 2*Y → (R:ℝ) ≤ Y → (S:ℝ) ≤ Y →
        (∀ d ∈ D, 0 < d) → ∀ g : ℕ → ℂ, (∀ r ∈ Icc 1 S, ‖g r‖ ≤ 1) →
        ∀ keep : ℕ → ℕ → ℕ → Prop,
          (∀ q ∈ Icc 1 R, ∀ r1 ∈ Icc 1 S, ∀ r2 ∈ Icc 1 S,
            q*r1 ∈ D → q*r2 ∈ D → keep q r1 r2 →
            Y^δ ≤ M/((q*r1).lcm (q*r2):ℝ)) →
          ‖commonWeightedPairSum P D R S g keep (nonzeroPairContribution M)‖ ≤ K := by
  obtain ⟨k,hk⟩ := exists_nat_gt (6/δ)
  have hk' : 6 ≤ δ*(k:ℝ) := by
    have := (div_lt_iff₀ hδ).mp hk
    linarith
  obtain ⟨C,hC,hbound⟩ := commonWeightedPairSum_short_period k
  refine ⟨4*C,by positivity,fun Y hY M hM P D R S hP hR hS hD g hg keep hperiod => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hp : Y^6 ≤ (1+Y^δ)^k := by
    calc
      Y^6 = Y^(6:ℝ) := by norm_num
      _ ≤ Y^(δ*(k:ℝ)) := Real.rpow_le_rpow_of_exponent_le hY hk'
      _ = (Y^δ)^k := by rw [Real.rpow_mul hY0.le,Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) (by linarith) k
  have hv : (P.card:ℝ)^2*(R:ℝ)^2*(S:ℝ)^2 ≤ 4*Y^6 := by
    calc
      _ ≤ (2*Y)^2*Y^2*Y^2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (P.card:ℝ)^2*(R:ℝ)^2*(S:ℝ)^2*(C/(1+Y^δ)^k) :=
      hbound M (Y^δ) hM (Real.rpow_pos_of_pos hY0 _) P D R S hD g hg keep hperiod
    _ ≤ (4*Y^6)*(C/(1+Y^δ)^k) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ ≤ 4*C := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*C by positivity)]

private theorem common_period_pos {q r1 r2 : ℕ} (hq : 0 < q) (h1 : 0 < r1)
    (h2 : 0 < r2) : 0 < ((q*r1).lcm (q*r2):ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.mul_pos hq h1).ne' (Nat.mul_pos hq h2).ne'))

/-- The true CRT period includes the divisor gcd(r1,r2) in its denominator. -/
theorem common_box_period_times_gcd {Y θ a : ℝ} (hY : 0 < Y) {q r1 r2 : ℕ}
    (hq : q ∈ Icc 1 ⌊Y^(ipSmallExponent a)⌋₊)
    (hr1 : r1 ∈ Icc 1 ⌊Y^(ipLargeExponentAt θ a)⌋₊)
    (hr2 : r2 ∈ Icc 1 ⌊Y^(ipLargeExponentAt θ a)⌋₊) :
    ((q*r1).lcm (q*r2):ℝ)*(r1.gcd r2:ℝ) ≤ Y^(2*θ-a+1/1000) := by
  have hf {e : ℝ} {n : ℕ} (hn : n ∈ Icc 1 ⌊Y^e⌋₊) : (n:ℝ) ≤ Y^e :=
    (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (Real.rpow_nonneg hY.le e))
  have hg : (r1.gcd r2:ℝ)*(r1.lcm r2:ℝ) = (r1:ℝ)*r2 := by
    exact_mod_cast Nat.gcd_mul_lcm r1 r2
  calc
    _ = (q:ℝ)*((r1.gcd r2:ℝ)*(r1.lcm r2:ℝ)) := by rw [Nat.lcm_mul_left]; push_cast; ring
    _ = (q:ℝ)*r1*r2 := by rw [hg]; ring
    _ ≤ Y^(ipSmallExponent a)*Y^(ipLargeExponentAt θ a)*Y^(ipLargeExponentAt θ a) :=
      mul_le_mul (mul_le_mul (hf hq) (hf hr1) (Nat.cast_nonneg _) (Real.rpow_nonneg hY.le _))
        (hf hr2) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hY,← Real.rpow_add hY]
      congr 1
      unfold ipSmallExponent ipLargeExponentAt
      ring

theorem common_box_mesh_of_gcd {Y θ a δ : ℝ} (hY : 0 < Y) {q r1 r2 : ℕ}
    (hq : q ∈ Icc 1 ⌊Y^(ipSmallExponent a)⌋₊)
    (hr1 : r1 ∈ Icc 1 ⌊Y^(ipLargeExponentAt θ a)⌋₊)
    (hr2 : r2 ∈ Icc 1 ⌊Y^(ipLargeExponentAt θ a)⌋₊)
    (hg : Y^(2*θ-1+1/1000+δ) ≤ (r1.gcd r2:ℝ)) :
    Y^δ ≤ Y^(1-a)/((q*r1).lcm (q*r2):ℝ) := by
  have hG : 0 < (r1.gcd r2:ℝ) :=
    Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left r2 (mem_Icc.mp hr1).1)
  have hL := common_period_pos (mem_Icc.mp hq).1 (mem_Icc.mp hr1).1 (mem_Icc.mp hr2).1
  apply (le_div_iff₀ hL).mpr
  have hp :
      (Y^δ*((q*r1).lcm (q*r2):ℝ))*(r1.gcd r2:ℝ) ≤ Y^(1-a)*(r1.gcd r2:ℝ) := by
    calc
      _ = Y^δ*(((q*r1).lcm (q*r2):ℝ)*(r1.gcd r2:ℝ)) := mul_assoc _ _ _
      _ ≤ Y^δ*Y^(2*θ-a+1/1000) :=
        mul_le_mul_of_nonneg_left (common_box_period_times_gcd hY hq hr1 hr2)
          (Real.rpow_nonneg hY.le _)
      _ = Y^(1-a)*Y^(2*θ-1+1/1000+δ) := by
        rw [← Real.rpow_add hY,← Real.rpow_add hY]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg hY.le _)
  by_contra! hc
  exact (not_lt_of_ge hp) (mul_lt_mul_of_pos_right hc hG)

def pairSignedNonzeroWhere (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℝ :=
  (commonWeightedPairSum P D R S g keep (nonzeroPairContribution M)).re +
    (commonWeightedPairSum P D R S g keep (nonzeroPairContribution (2*M))).re

/-- The same gcd condition pays both smooth scales with the actual bounded
complex coefficients. Its constant is independent of the angle and level. -/
theorem pairSignedNonzeroWhere_bounded_of_gcd (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∀ θ a b c : ℝ, 499/1000 ≤ θ → θ ≤ 73/128 → h2BoxAngles a b c →
      ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d) →
      ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(ipLargeExponentAt θ a)) g →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
        (∀ q ∈ Icc 1 ⌊Y^(ipSmallExponent a)⌋₊,
          ∀ r1 ∈ Icc 1 ⌊Y^(ipLargeExponentAt θ a)⌋₊,
          ∀ r2 ∈ Icc 1 ⌊Y^(ipLargeExponentAt θ a)⌋₊, q*r1 ∈ D → q*r2 ∈ D →
          keep q r1 r2 → Y^(2*θ-1+1/1000+δ) ≤ (r1.gcd r2:ℝ)) →
        |pairSignedNonzeroWhere (TwinH2.boxPrimes (Y^a)) D ⌊Y^(ipSmallExponent a)⌋₊
          ⌊Y^(ipLargeExponentAt θ a)⌋₊ g keep (Y^(b+c))| ≤ K := by
  obtain ⟨K,hK,hbound⟩ := commonWeightedPairSum_short_period_bounded δ hδ
  refine ⟨K+K,by positivity,fun Y hY θ a b c hθlow hθhigh hang D hD g hg keep hguard => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  let r := ipSmallExponent a
  let s := ipLargeExponentAt θ a
  let P := TwinH2.boxPrimes (Y^a)
  let M := Y^(b+c)
  have hM : 0 < M := Real.rpow_pos_of_pos hY0 _
  have ha : a ≤ 1 := by linarith [hang.2.1]
  have hr : r ≤ 1 := by dsimp [r,ipSmallExponent]; linarith [hang.2.1]
  have hs : s ≤ 1 := by dsimp [s,ipLargeExponentAt]; linarith [hang.1]
  have hpow (e : ℝ) (he : e ≤ 1) : Y^e ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY he
  have hf (e : ℝ) (he : e ≤ 1) : (⌊Y^e⌋₊:ℝ) ≤ Y :=
    (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans (hpow e he)
  have hP : (P.card:ℝ) ≤ 2*Y :=
    (TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg hY0.le a)).trans
      (mul_le_mul_of_nonneg_left (hpow a ha) (by norm_num))
  have hb (μ : ℝ) (hμ : M ≤ μ) :
      ‖commonWeightedPairSum P D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep (nonzeroPairContribution μ)‖ ≤ K := by
    apply hbound Y hY μ (lt_of_lt_of_le hM hμ) P D _ _ hP (hf r hr) (hf s hs) hD g
      (fun n _ => hg.2 n) keep
    intro q hq r1 hr1 r2 hr2 hd1 hd2 hk
    have hmesh := common_box_mesh_of_gcd hY0 hq hr1 hr2 (hguard q hq r1 hr1 r2 hr2 hd1 hd2 hk)
    have hmEq : Y^(1-a) = M := by
      dsimp only [M]
      congr 1
      linarith [hang.2.2.2.2]
    rw [hmEq] at hmesh
    exact hmesh.trans (div_le_div_of_nonneg_right hμ (Nat.cast_nonneg _))
  unfold pairSignedNonzeroWhere
  apply (abs_add_le _ _).trans
  exact add_le_add ((Complex.abs_re_le_norm _).trans (hb M le_rfl))
    ((Complex.abs_re_le_norm _).trans (hb (2*M) (by linarith)))

/-- At .541 the complete large-gcd layer, including both original
carrier masks, is bounded even before the allowed logarithmic budget. -/
theorem pairSignedNonzero_gcd_0541 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d) →
      ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(ipLargeExponentAt (541/1000) a)) g →
      |pairSignedNonzeroWhere (TwinH2.boxPrimes (Y^a)) D ⌊Y^(ipSmallExponent a)⌋₊
        ⌊Y^(ipLargeExponentAt (541/1000) a)⌋₊ g
        (fun _ r1 r2 => Y^(84/1000:ℝ) ≤ (r1.gcd r2:ℝ)) (Y^(b+c))| ≤ K := by
  obtain ⟨K,hK,hbound⟩ := pairSignedNonzeroWhere_bounded_of_gcd (1/1000) (by norm_num)
  refine ⟨K,hK,fun Y hY a b c hang D hD g hg => ?_⟩
  apply hbound Y hY (541/1000) a b c (by norm_num) (by norm_num) hang D hD g hg
  intro q hq r1 hr1 r2 hr2 hd1 hd2 hkeep
  norm_num at *
  exact hkeep

theorem highSignedNonzero_of_short_period {θ : ℝ} (hlo : 499/1000 ≤ θ)
    (hhi : θ < 999/2000) : HighSignedNonzeroEstimateAt θ := by
  let δ := 999/1000-2*θ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨K,hK,hbound⟩ := pairSignedNonzeroWhere_bounded_of_gcd δ hδ
  have hpay := power_gap_log_saving (ε := 1) (K := 1) (by norm_num) (by norm_num) 62
  refine ⟨K,hK,?_⟩
  filter_upwards [hpay,eventually_ge_atTop (Real.exp 1)] with Y hp hY
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hlog : 1 ≤ log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  intro a b c hang
  dsimp only
  intro g hg
  let D := (TwinH2.boxModuli (Y^θ)).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
  have hD : ∀ d ∈ D, 0 < d := fun d hd => lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hd).2
  have hb := hbound Y hY1.le θ a b c hlo (by linarith) hang D hD g hg (fun _ _ _ => True)
  have hb' : pairSignedNonzeroContribution (TwinH2.boxPrimes (Y^a)) D
      ⌊Y^(ipSmallExponent a)⌋₊ ⌊Y^(ipLargeExponentAt θ a)⌋₊ g (Y^(b+c)) ≤ K := by
    apply (le_abs_self _).trans
    apply hb
    intro q hq r1 hr1 r2 hr2 hd1 hd2 hguard
    have he : 2*θ-1+1/1000+δ = 0 := by dsimp [δ]; ring
    rw [he,Real.rpow_zero]
    exact_mod_cast Nat.gcd_pos_of_pos_left r2 (mem_Icc.mp hr1).1
  have hone : 1 ≤ Y^(1+a)/(log Y)^62 := by
    calc
      1 ≤ Y^a*log Y := one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hY1.le (by linarith [hang.1])) hlog
      _ = 1*Y^(1+a-1)*log Y := by rw [show 1+a-1 = a by ring,one_mul]
      _ ≤ _ := hp a
  calc
    _ ≤ K := hb'
    _ ≤ K*(Y^(1+a)/(log Y)^62) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hK
    _ = _ := (mul_div_assoc _ _ _).symm

theorem fixedSplit_of_short_period {θ : ℝ} (hlo : 499/1000 ≤ θ)
    (hhi : θ < 999/2000) : FixedSplitBoxEstimateAt θ :=
  fixedSplit_of_highSignedNonzero_at hlo (by linarith) (highSignedNonzero_of_short_period hlo hhi)

#print axioms commonWeightedPairSum_short_period_bounded
#print axioms common_box_mesh_of_gcd
#print axioms pairSignedNonzeroWhere_bounded_of_gcd
#print axioms pairSignedNonzero_gcd_0541
#print axioms highSignedNonzero_of_short_period
#print axioms fixedSplit_of_short_period
end TwinH2.Linnik
