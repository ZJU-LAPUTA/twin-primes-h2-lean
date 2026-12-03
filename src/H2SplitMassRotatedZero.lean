import H2LinnikSignedNonzeroAt

/-! Uniform corrections for the rotated short prime and common modulus.
At the endpoint u=.455 the principal envelope has the gap .004. -/

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

theorem principal_rotated_expression_le_power {Y a r s C : ℝ}
    (hY : Real.exp 1  ≤  Y) (ha : a  ≤  455/1000)
    (hr0 : 0  ≤  r) (hs0 : 0  ≤  s) (hrs : r+s  ≤  541/1000) (hC : 0  ≤  C) :
    C*(2*Y^a)^2*
      (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
        (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤ 
      (67109888*C)*Y^(1+a-4/1000)*(log Y)^24 := by
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL : 1  ≤  log Y := by
    simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have hr1 : r  ≤  1 := by linarith
  have hs1 : s  ≤  1 := by linarith
  have hlogs : ∀ t : ℝ, 0 ≤ t  →  t ≤ 1  → 
      0 ≤ 1+log (Y^t) ∧ 1+log (Y^t) ≤ 2*log Y := by
    intro t ht0 ht1
    rw [log_rpow hY0]
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_right ht1 (by linarith : 0 ≤ log Y)]
  obtain ⟨hR0,hR⟩ := hlogs r hr0 hr1
  obtain ⟨hS0,hS⟩ := hlogs s hs0 hs1
  have hp1 : (Y^a)^2*Y^r*Y^s = Y^(2*a+r+s) := by
    rw [pow_two,← Real.rpow_add hY0,← Real.rpow_add hY0,← Real.rpow_add hY0]
    congr 1
    ring
  have hp2 : (Y^a)^2 = Y^(2*a) := by
    rw [pow_two,← Real.rpow_add hY0]
    congr 1
    ring
  have hpow1 : Y^(2*a+r+s)  ≤  Y^(1+a-4/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hpow2 : Y^(2*a)  ≤  Y^(1+a-4/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hLpow : (log Y)^7  ≤  (log Y)^24 :=
    pow_le_pow_right₀ hL (by norm_num)
  calc
    _  ≤  C*(2*Y^a)^2*
      (2*Y^r*Y^s*(2*log Y)^3*(2*log Y)^4+
        (2*log Y)^16*(2*log Y)^8) := by
      gcongr
    _ = 1024*C*((Y^a)^2*Y^r*Y^s)*(log Y)^7+
        67108864*C*(Y^a)^2*(log Y)^24 := by ring
    _ = 1024*C*Y^(2*a+r+s)*(log Y)^7+
        67108864*C*Y^(2*a)*(log Y)^24 := by rw [hp1,hp2]
    _  ≤  1024*C*Y^(1+a-4/1000)*(log Y)^24+
        67108864*C*Y^(1+a-4/1000)*(log Y)^24 := by
      gcongr
    _ = _ := by ring

theorem principal_rotated_expression_log62 {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000  →  0 ≤ r  →  0 ≤ s  →  r+s ≤ 541/1000  → 
      C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤ 
        Y^(1+a)/(log Y)^62 := by
  have he := power_gap_polynomial_log_saving (ε:=4/1000) (K:=67109888*C)
    (by norm_num) (by positivity) 24 62
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a r s ha hr hs hrs
  exact (principal_rotated_expression_le_power hY ha hr hs hrs hC).trans (hpay a)

theorem principal_rotated_sum_log62 :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 455/1000 → 0 ≤ r → 0 ≤ s → r+s ≤ 541/1000 →
      ∀ M : ℝ, 0 < M → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum (TwinH2.boxPrimes (Y^a)) D
          ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep (principalPairRemainder M)‖ ≤
        Y^(1+a)/(log Y)^62 := by
  obtain ⟨C,hC,hbound⟩ := principal_pair_sum_arithmetic_bound
  have he := principal_rotated_expression_log62 hC.le
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with Y hpay hY
  intro a r s ha hr hs hrs M hM D hD g hg keep
  have hR : 1 ≤ Y^r := Real.one_le_rpow hY hr
  have hS : 1 ≤ Y^s := Real.one_le_rpow hY hs
  have hLr : 0 ≤ 1+log (Y^r) := by have := log_nonneg hR; linarith
  have hLs : 0 ≤ 1+log (Y^s) := by have := log_nonneg hS; linarith
  have hcard := TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg (by linarith : 0 ≤ Y) a)
  have he0 : 0 ≤ 2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
      (1+log (Y^r))^16*(1+log (Y^s))^8 := by positivity
  calc
    _ ≤ C*((TwinH2.boxPrimes (Y^a)).card:ℝ)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      hbound M hM _ D _ _ hR hS hD g hg keep
    _ ≤ C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) hC.le) he0
    _ ≤ _ := hpay a r s ha hr hs hrs


/-- Both corrections for every modulus subset, pair restriction and bounded
complex inner coefficient. The smoothing scale may be any positive real. -/
theorem rotated_zero_and_principal_log62 :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → 0 ≤ r → r ≤ u-1/1000 →
      0 ≤ s → s ≤ 542/1000-u → ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)),
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop, ∀ M : ℝ, 0 < M →
        ‖weightedCenteredZeroMode (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep M‖ ≤
          K*M*Y^(2*u)/(log Y)^62 ∧
        ‖commonWeightedPairSum (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep
          (principalPairRemainder M)‖ ≤ Y^(1+u)/(log Y)^62 := by
  obtain ⟨K,hK,hzero⟩ := weightedCenteredZeroMode_box_log62 (1/1000 : ℝ) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [hzero,principal_rotated_sum_log62,eventually_ge_atTop (1 : ℝ)] with Y hz hp hY
  intro u r s hu hU hr hru hs hsu D hD g hg keep M hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hf (e : ℝ) (he : e ≤ 1) : (⌊Y^e⌋₊ : ℝ) ≤ Y := by
    apply (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY he
  have hfloor (e : ℝ) (he : 0 ≤ e) : 1 ≤ ⌊Y^e⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hY he)
  have hcut : (⌊Y^r⌋₊ : ℝ) ≤ Y^(u-1/1000) :=
    (Nat.floor_le (Real.rpow_nonneg hY₀.le _)).trans (Real.rpow_le_rpow_of_exponent_le hY hru)
  have hmod {d : ℕ} (hd : d ∈ D) : 0 < d ∧ d.Coprime 2 ∧ (d : ℝ) ≤ Y^(541/1000 : ℝ) := by
    obtain ⟨hi,hodd⟩ := mem_filter.mp (hD hd)
    exact ⟨(mem_Icc.mp hi).1,hodd,(Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (Nat.floor_le (Real.rpow_nonneg hY₀.le _))⟩
  exact ⟨hz u (541/1000) M ⌊Y^s⌋₊ ⌊Y^r⌋₊ (by linarith) (by norm_num) hM
    (hfloor s hs) (hfloor r hr) (hf s (by linarith)) (hf r (by linarith)) hcut
    D (fun _ hd => (hmod hd).2.2) g hg keep,
    hp u r s hU hr hs (by linarith) M hM D (fun _ hd => ⟨(hmod hd).1,(hmod hd).2.1⟩)
      g hg keep⟩

/-- The genuine two smoothing scales with the entire signed nonzero sum. -/
theorem rotated_pair_energy_le_signed_nonzero :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u v w r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → u+v+w=1 →
      0 ≤ r → r ≤ u-1/1000 → 0 ≤ s → s ≤ 542/1000-u →
      ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)), ∀ g : ℕ → ℂ,
      (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
        pairSmoothBlockEnergy (boxPrimes (Y^u)) D (Y^r) (Y^s) g (Y^(v+w)) ≤
          pairSignedNonzeroContribution (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g (Y^(v+w))+
          K*Y^(1+u)/(log Y)^62 := by
  obtain ⟨K,hK,hmodes⟩ := rotated_zero_and_principal_log62
  refine ⟨3*K+2,by positivity,?_⟩
  filter_upwards [hmodes,eventually_ge_atTop (1 : ℝ)] with Y hm hY
  intro u v w r s hu hU hsum hr hru hs hsu D hD g hg
  let P := boxPrimes (Y^u)
  let R := ⌊Y^r⌋₊
  let S := ⌊Y^s⌋₊
  let M := Y^(v+w)
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hM : 0 < M := Real.rpow_pos_of_pos hY₀ _
  have hsingle (μ : ℝ) (hμ : 0 < μ) :
      smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g μ ≤
        (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution μ)).re+
          (K*μ*Y^(2*u)+Y^(1+u))/(log Y)^62 := by
    obtain ⟨hz,hp⟩ := hm u r s hu hU hr hru hs hsu D hD g hg (fun _ _ _ => True) μ hμ
    apply (smoothWeightedBlockEnergy_le_two_norms_signed_nonzero P D R S g μ).trans
    change ‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ‖ ≤ _ at hz
    change ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ)‖ ≤ _ at hp
    rw [add_div]
    linarith only [hz,hp]
  have hpower : M*Y^(2*u)=Y^(1+u) := by
    dsimp only [M]
    rw [← Real.rpow_add hY₀]
    congr 1
    linarith
  rw [pairSmoothBlockEnergy_floor]
  unfold pairSmoothBlockEnergy pairSignedNonzeroContribution
  apply (add_le_add (hsingle M hM) (hsingle (2*M) (by positivity))).trans_eq
  calc
    _ = (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M)).re+
        (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution (2*M))).re+
        (3*K*(M*Y^(2*u))+2*Y^(1+u))/(log Y)^62 := by ring
    _ = _ := by rw [hpower]; ring

#print axioms principal_rotated_sum_log62
#print axioms rotated_zero_and_principal_log62
#print axioms rotated_pair_energy_le_signed_nonzero

end TwinH2.Linnik
