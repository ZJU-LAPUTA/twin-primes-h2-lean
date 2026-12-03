import H2SplitDistributionRemainder
import H2SplitFouvryGruppRotation
import H2LinnikSignedNonzeroAt
import H2LinnikSmallGcdFinal

/-! Large common divisors in the original *rotated* nonzero Poisson sum.
The outer r is the common large factor; the independent weighted factors
are q₁ and q₂. The physical diagonal does not use the difference congruence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik

/-- A disjoint equality on the literal carrier, for any external modulus-pair mask. -/
theorem rotated_gcd_split (P D : Finset ℕ) (R S L G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hL : ∀ n ∈ P, ∀ k ∈ P, n ≤ k+L) :
    commonWeightedPairSum P D R S g (fun r q₁ q₂ => keep r q₁ q₂ ∧ G ≤ q₁.gcd q₂)
        (nonzeroPairContribution M) =
      diagonalSignedNonzero P D R S g (fun r q₁ q₂ => keep r q₁ q₂ ∧ G ≤ q₁.gcd q₂) M +
      strictBandSigned P D R S L G g keep M := by
  unfold diagonalSignedNonzero strictBandSigned
  rw [← commonWeightedPairSum_add]
  unfold commonWeightedPairSum
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q₁ _
  apply sum_congr rfl; intro q₂ _
  split_ifs
  · congr 1
    apply sum_congr rfl; intro n hn
    apply sum_congr rfl; intro k hk
    by_cases he : n=k
    · subst k; simp
    · have h₁ := hL n hn k hk
      have h₂ := hL k hk n hn
      have hb : (n<k ∧ k≤n+L) ∨ (k<n ∧ n≤k+L) := by omega
      simp [he,hb]
  · rfl

private theorem rotated_tau {e : ℝ} (he : 0<e) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, 0<j → (j.divisors.card:ℝ) ≤ C*(j:ℝ)^e := by
  obtain ⟨C,hC,h⟩ := divisors_completion_loss he
  refine ⟨C,hC,fun j hj => ?_⟩
  have hl := log_nonneg (show (1:ℝ)≤j by exact_mod_cast hj)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1≤3+2*log j)).trans (h j hj)

private theorem rotated_logs : ∀ᶠ Y : ℝ in atTop, ∀ R S : ℕ, 1≤R → 1≤S →
    (R:ℝ)≤Y → (S:ℝ)≤Y →
    (1+log (R:ℝ))*(1+log (S:ℝ))^3 ≤ 16*Y^(1/4000:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1/4000)).bound zero_lt_one
  filter_upwards [h,eventually_ge_atTop (exp 1)] with Y hy hY
  have hY0 := (exp_pos 1).trans_le hY
  have hL : 1 ≤ log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have h4 : (log Y)^4 ≤ Y^(1/4000:ℝ) := by
    norm_cast at hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(log Y)^4),
      abs_of_nonneg (rpow_nonneg hY0.le _),one_mul] using hy
  intro R S hR hS hRY hSY
  have hr : (1:ℝ)≤R := by exact_mod_cast hR
  have hs : (1:ℝ)≤S := by exact_mod_cast hS
  have hr' := log_le_log (by linarith : (0:ℝ)<R) hRY
  have hs' := log_le_log (by linarith : (0:ℝ)<S) hSY
  have hl := log_nonneg hs
  calc
    _ ≤ (2*log Y)*(2*log Y)^3 := mul_le_mul (by linarith)
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by linarith)
    _ = 16*(log Y)^4 := by ring
    _ ≤ _ := by gcongr

private theorem rotated_support {Y u M : ℝ} (hY : 1≤Y) (hu : u≤1) (hN : 2≤Y^u)
    (hM : 0<M) (hM' : M≤8*Y^(1-u)) :
    (∀ n ∈ boxPrimes (Y^u), 3≤n) ∧
    (∀ n ∈ boxPrimes (Y^u), ∀ m ∈ dyadicCutoffNatSupport M, ((m*n:ℕ):ℝ)≤64*Y) ∧
    ((dyadicCutoffNatSupport M).card:ℝ)≤26*Y^(1-u) := by
  have hY0 := zero_lt_one.trans_le hY
  have hV : 1≤Y^(1-u) := one_le_rpow hY (by linarith)
  have hc := (Nat.ceil_lt_add_one (show 0≤3*M by positivity)).le
  have hmul : Y^(1-u)*Y^u=Y := by rw [← rpow_add hY0,sub_add_cancel,rpow_one]
  refine ⟨?_,?_,?_⟩
  · intro n hn
    exact_mod_cast (hN.trans_lt (mem_filter.mp hn).2.1 : (2:ℝ)<n)
  · intro n hn m hm
    have hh : (n:ℝ)≤⌊2*Y^u⌋₊ := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2
    have hn' := hh.trans (Nat.floor_le (by positivity : (0:ℝ)≤2*Y^u))
    have hm' : (m:ℝ)≤⌈3*M⌉₊ := by exact_mod_cast (mem_Icc.mp hm).2
    have hm'' : (m:ℝ)≤32*Y^(1-u) := by linarith
    push_cast
    calc
      _ ≤ (32*Y^(1-u))*(2*Y^u) := mul_le_mul hm'' hn' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [show (32*Y^(1-u))*(2*Y^u)=64*(Y^(1-u)*Y^u) by ring,hmul]
  · simp only [dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith

/-- Uniform *power* bounds for the two disjoint pieces. The dyadic endpoints
may be enlarged by two on the common factor and the smooth scale by eight.
The independent support can even be any positive S<=Y. -/
theorem rotated_large_gcd_powers :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u M : ℝ, 39/100≤u → u≤455/1000 →
      0<M → M≤8*Y^(1-u) → ∀ R S : ℕ, 1≤R → 1≤S →
      (R:ℝ)≤2*Y^(u-1/1000) → (S:ℝ)≤Y → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d ∧ d.Coprime 2) → ∀ g : ℕ → ℂ, (∀ s∈Icc 1 S, ‖g s‖≤1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      let P := boxPrimes (Y^u)
      let G := ⌈Y^(1/2000:ℝ)⌉₊
      ‖diagonalSignedNonzero P D R S g keep M‖ ≤
        K*Y^(1+u-3/4000) ∧
      ‖strictBandSigned P D R S ⌊2*Y^u⌋₊ G g keep M‖ ≤ K*Y^(1+u-1/4000) := by
  let e : ℝ := 1/16000
  let E : ℝ := 1/4000
  have he : 0<e := by norm_num [e]
  have hE : 0<E := by norm_num [E]
  obtain ⟨C,hC,hτ⟩ := rotated_tau he
  obtain ⟨A,hA,hdiag⟩ := diagonalSignedNonzero_le hE
  let Kd := 4*(26*A*64^E+128*|dyadicCutoffMass|)
  let Ko := 8*(26*(C*64^e)^4+128*|dyadicCutoffMass|)
  refine ⟨max Kd Ko,le_trans (by dsimp [Kd]; positivity) (le_max_left _ _),?_⟩
  filter_upwards [rotated_logs,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<39/100)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)]
    with Y hlogs hNlo hhalf hY
  intro u M hu hU hM hM' R S hR hS hR' hS' D hD g hg keep
  dsimp only
  have hY0 := zero_lt_one.trans_le hY
  let P := boxPrimes (Y^u)
  let G := ⌈Y^(1/2000:ℝ)⌉₊
  let L := ⌊2*Y^u⌋₊
  let T := ⌊C*(64*Y)^e⌋₊
  have hRY : (R:ℝ)≤Y := hR'.trans <| calc
    _ ≤ Y^(1/2:ℝ)*Y^(u-1/1000) := mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = Y^(1/2+(u-1/1000)) := (rpow_add hY0 _ _).symm
    _ ≤ Y := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hY (show 1/2+(u-1/1000)≤1 by linarith)
  have hs := rotated_support hY (by linarith : u≤1) (hNlo.trans (rpow_le_rpow_of_exponent_le hY hu)) hM hM'
  have hP := TwinH2.boxPrimes_card_le_twice (rpow_nonneg hY0.le u)
  have hlog := hlogs R S hR hS hRY hS'
  have hrlog := log_nonneg (show (1:ℝ)≤R by exact_mod_cast hR)
  have hslog := log_nonneg (show (1:ℝ)≤S by exact_mod_cast hS)
  have hcube : (1+log (S:ℝ))^3 ≤ 16*Y^E :=
    (le_mul_of_one_le_left (by positivity) (by linarith : 1≤1+log (R:ℝ))).trans hlog
  have hG' : Y^(1/2000:ℝ)≤(G:ℝ) := Nat.le_ceil _
  have hG : 0<G := by
    exact_mod_cast ((rpow_pos_of_pos hY0 (1/2000:ℝ)).trans_le hG' : (0:ℝ)<G)
  have hLG : (↑(L/G):ℝ)≤2*Y^(u-1/2000) := by
    calc
      _ ≤ (L:ℝ)/(G:ℝ) := Nat.cast_div_le
      _ ≤ (2*Y^u)/Y^(1/2000:ℝ) := div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hG'
      _ = _ := by rw [rpow_sub hY0]; ring
  have hT (m : ℕ) (hm : m∈dyadicCutoffNatSupport M) (hm0 : m≠0) (n : ℕ) (hn : n∈P) :
      (m*n-2).divisors.card ≤ T := by
    have hn' := hs.1 n hn
    have hm' := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm0)
    apply Nat.le_floor
    apply (hτ _ (by omega : 0 < m*n-2)).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
      ((by exact_mod_cast Nat.sub_le (m*n) 2 : ((m*n-2:ℕ):ℝ)≤((m*n:ℕ):ℝ)).trans (hs.2.1 n hn m hm)) he.le) hC.le
  have hTp : (T:ℝ)^4≤(C*64^e)^4*Y^E := by
    calc
      _ ≤ (C*(64*Y)^e)^4 := pow_le_pow_left₀ (Nat.cast_nonneg T) (Nat.floor_le (by positivity)) 4
      _ = _ := by
        rw [mul_rpow (by norm_num : (0:ℝ)≤64) hY0.le,
          show C*(64^e*Y^e)=(C*64^e)*Y^e by ring,mul_pow,← rpow_mul_natCast hY0.le]
        norm_num [e,E]
  have h64 : (64*Y)^E=64^E*Y^E := mul_rpow (by norm_num) hY0.le
  constructor
  · have hb := hdiag P D R S g keep M (64*Y)
      hM (by positivity) hs.1 hs.2.1 hD hg
    have hpow : Y^u*Y^(u-1/1000)*Y^(1-u)*Y^E=Y^(1+u-3/4000) := by
      rw [← rpow_add hY0,← rpow_add hY0,← rpow_add hY0]; congr 1; dsimp [E]; ring
    calc
      _ ≤ ((2*Y^u)*(2*Y^(u-1/1000)))*
          ((26*Y^(1-u))*A*(64^E*Y^E)+(8*Y^(1-u)) * |dyadicCutoffMass| * (16*Y^E)) := by
        apply hb.trans
        rw [h64]
        gcongr
        all_goals first | exact hP | exact hR' | exact hs.2.2
      _ = Kd*Y^(1+u-3/4000) := by rw [←hpow]; dsimp [Kd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hb := strictBandSigned_le P D R S L G T hG g keep M hM hs.1 hD hg hT
    have hzero : (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3 ≤
        ((8*Y^(1-u))*|dyadicCutoffMass|)*(16*Y^E) := by
      rw [mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hM' (abs_nonneg _)) hlog (by positivity) (by positivity)
    have hphys := mul_le_mul hs.2.2 hTp (by positivity) (by positivity)
    have hpow : Y^u*Y^(u-1/2000)*Y^(1-u)*Y^E=Y^(1+u-1/4000) := by
      rw [← rpow_add hY0,← rpow_add hY0,← rpow_add hY0]; congr 1; dsimp [E]; ring
    calc
      _ ≤ 2*((2*Y^u)*(2*Y^(u-1/2000))*
          ((26*Y^(1-u))*((C*64^e)^4*Y^E)+((8*Y^(1-u))*|dyadicCutoffMass|)*(16*Y^E))) := by
        apply hb.trans
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hP hLG (Nat.cast_nonneg _) (by positivity))
          (add_le_add hphys hzero) (by positivity) (by positivity)) (by norm_num)
      _ = Ko*Y^(1+u-1/4000) := by rw [←hpow]; dsimp [Ko]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Every fixed log power is paid by the complete large-gcd operator,
uniformly before both the modulus carrier and its complex coefficient. -/
theorem rotated_large_gcd_log (j : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ u M : ℝ, 39/100≤u → u≤455/1000 →
      0<M → M≤8*Y^(1-u) → ∀ R S : ℕ, 1≤R → 1≤S →
      (R:ℝ)≤2*Y^(u-1/1000) → (S:ℝ)≤Y → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d ∧ d.Coprime 2) → ∀ g : ℕ → ℂ, (∀ s∈Icc 1 S, ‖g s‖≤1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum (boxPrimes (Y^u)) D R S g
        (fun r q₁ q₂ => keep r q₁ q₂ ∧ ⌈Y^(1/2000:ℝ)⌉₊≤q₁.gcd q₂)
        (nonzeroPairContribution M)‖ ≤ Y^(1+u)/(log Y)^j := by
  obtain ⟨K,hK,hbound⟩ := rotated_large_gcd_powers
  have hpay := power_gap_log_saving (ε := 1/4000) (K := 2*K) (by norm_num) (by positivity) j
  filter_upwards [hbound,hpay,eventually_ge_atTop (exp 1)] with Y hb hy hY
  have hY1 := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).le.trans hY
  have hL : 1≤log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  intro u M hu hU hM hM' R S hR hS hR' hS' D hD g hg keep
  let P := boxPrimes (Y^u)
  let B := ⌊2*Y^u⌋₊
  let G := ⌈Y^(1/2000:ℝ)⌉₊
  have hspan (n : ℕ) (hn : n∈P) (k : ℕ) (_hk : k∈P) : n≤k+B :=
    (mem_Icc.mp (mem_filter.mp hn).1).2.trans (Nat.le_add_left _ _)
  have hpiece := hb u M hu hU hM hM' R S hR hS hR' hS' D hD g hg
  have hd := (hpiece (fun r q₁ q₂ => keep r q₁ q₂ ∧ G≤q₁.gcd q₂)).1
  have ho := (hpiece keep).2
  rw [rotated_gcd_split P D R S B G g keep M hspan]
  have hdp : K*Y^(1+u-3/4000) ≤ K*Y^(1+u-1/4000) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hY1 (by linarith)) hK
  calc
    _ ≤ K*Y^(1+u-1/4000)+K*Y^(1+u-1/4000) :=
      (norm_add_le _ _).trans (add_le_add (hd.trans hdp) ho)
    _ = (2*K)*Y^(1+u-1/4000) := by ring
    _ ≤ (2*K)*Y^(1+u-1/4000)*log Y := le_mul_of_one_le_right (by positivity) hL
    _ ≤ _ := hy u

/-- The difference on both true smooth scales of the rotated H2 carrier.
Any subset D of the .541 odd moduli is permitted, including the high range.
M may be the physical product scale, its rounded dyadic base, or twice that
base. Both M and 2M are present inside the displayed original operator. -/
theorem rotated_original_sub_small_gcd (j : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    let P := boxPrimes (Y^u)
    ∀ D ⊆ boxModuli (Y^(541/1000:ℝ)), ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(542/1000-u)) g →
    ∀ M : ℝ, 0<M → M≤4*Y^(a+max b c) →
      |pairSignedNonzeroContribution P D R S g M -
        pairSignedNonzeroWhere P D R S g (fun _ q₁ q₂ => (q₁.gcd q₂:ℝ)<Y^(1/2000:ℝ)) M| ≤
      2*(Y^(1+u)/(log Y)^j) := by
  filter_upwards [rotated_large_gcd_log j,eventually_ge_atTop (1:ℝ)] with Y hb hY
  intro a b c hang
  dsimp only
  intro D hD g hg M hM hM'
  let u := min b c
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  let P := boxPrimes (Y^u)
  let low := fun (_r q₁ q₂ : ℕ) => (q₁.gcd q₂:ℝ)<Y^(1/2000:ℝ)
  obtain ⟨hlo,hhi,_,hsum⟩ := fg_min_long_data hang
  have hY0 := zero_lt_one.trans_le hY
  have hscale : a+max b c=1-u := by dsimp only [u]; linarith
  rw [hscale] at hM'
  have hR : 1≤R := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hY (by dsimp [u]; linarith)
  have hS : 1≤S := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hY (by dsimp [u]; linarith)
  have hRR : (R:ℝ)≤2*Y^(u-1/1000) :=
    (Nat.floor_le (rpow_nonneg hY0.le _)).trans (by linarith [rpow_pos_of_pos hY0 (u-1/1000)])
  have hSS : (S:ℝ)≤Y := calc
    _ ≤ Y^(542/1000-u) := Nat.floor_le (rpow_nonneg hY0.le _)
    _ ≤ Y^(1:ℝ) := rpow_le_rpow_of_exponent_le hY (by dsimp [u]; linarith)
    _ = Y := rpow_one _
  have hD' (d : ℕ) (hd : d∈D) : 0<d ∧ d.Coprime 2 := by
    have h := mem_filter.mp (hD hd)
    exact ⟨(mem_Icc.mp h.1).1,h.2⟩
  have single (μ : ℝ) (hμ : 0<μ) (hμ' : μ≤8*Y^(1-u)) :
      ‖commonWeightedPairSum P D R S g (fun r q₁ q₂ => ¬ low r q₁ q₂)
        (nonzeroPairContribution μ)‖ ≤ Y^(1+u)/(log Y)^j := by
    have h := hb u μ hlo hhi hμ hμ' R S hR hS hRR hSS D hD' g (fun s _ => hg.2 s)
      (fun _ _ _ => True)
    simpa only [P,R,S,low,not_lt,Nat.ceil_le,true_and] using h
  have h₁ := single M hM (by linarith [rpow_pos_of_pos hY0 (1-u)])
  have h₂ := single (2*M) (by positivity) (by linarith)
  change |pairSignedNonzeroContribution P D R S g M - pairSignedNonzeroWhere P D R S g low M| ≤ _
  rw [pairSignedNonzero_partition P D R S g low M,add_sub_cancel_left]
  unfold pairSignedNonzeroWhere
  exact (abs_add_le _ _).trans ((add_le_add ((Complex.abs_re_le_norm _).trans h₁)
      ((Complex.abs_re_le_norm _).trans h₂)).trans_eq (by ring))

#print axioms rotated_gcd_split
#print axioms rotated_large_gcd_powers
#print axioms rotated_large_gcd_log
#print axioms rotated_original_sub_small_gcd
end TwinH2.Linnik
