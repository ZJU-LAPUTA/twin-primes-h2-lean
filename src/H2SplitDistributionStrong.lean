import H2SplitDistributionDiagonal
import H2DiagonalBudget

/-! Power saving in the equal-short-prime part at the fixed level .565. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

def strongHighModuli (Y : ℝ) : Finset ℕ :=
  (TwinH2.boxModuli (Y^(565/1000:ℝ))).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)

theorem strongHighModuli_odd (Y : ℝ) (d : ℕ) (hd : d ∈ strongHighModuli Y) :
    0 < d ∧ d.Coprime 2 := by
  have hh := mem_filter.mp (mem_filter.mp hd).1
  exact ⟨(mem_Icc.mp hh.1).1,hh.2⟩

/-- Uniform support bounds at every smooth scale between the two original
scales. Both endpoints are included. -/
theorem strong_support {Y a M : ℝ} (hY : 1 ≤ Y) (ha : 1/10 ≤ a) (hA : a ≤ 14/100)
    (hshort : 2 ≤ Y^(1/10:ℝ)) (hM₁ : Y^(1-a) ≤ M) (hM₂ : M ≤ 2*Y^(1-a)) :
    (∀ n ∈ TwinH2.boxPrimes (Y^a), 3 ≤ n) ∧
    (∀ n ∈ TwinH2.boxPrimes (Y^a), ∀ m ∈ dyadicCutoffNatSupport M, ((m*n : ℕ) : ℝ) ≤ 16*Y) ∧
      ((dyadicCutoffNatSupport M).card : ℝ) ≤ 10*Y^(1-a) := by
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hN := Real.rpow_le_rpow_of_exponent_le hY ha
  have hV : 1 ≤ Y^(1-a) := Real.one_le_rpow hY (by linarith)
  have hM : (0:ℝ) ≤ 3*M := by linarith
  have hceil := (Nat.ceil_lt_add_one hM).le
  have hmul : Y^(1-a)*Y^a = Y := by
    rw [← Real.rpow_add hY0,sub_add_cancel,Real.rpow_one]
  refine ⟨?_,?_,?_⟩
  · intro n hn
    have hh := (mem_filter.mp hn).2.1
    have h : (2 : ℝ) < n := lt_of_le_of_lt (hshort.trans hN) hh
    exact_mod_cast h
  · intro n hn m hm
    have hh : (n : ℝ) ≤ ⌊2*Y^a⌋₊ := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2
    have hn' := hh.trans (Nat.floor_le (by positivity : (0:ℝ) ≤ 2*Y^a))
    have hm' : (m : ℝ) ≤ ⌈3*M⌉₊ := by exact_mod_cast (mem_Icc.mp hm).2
    have hm'' : (m : ℝ) ≤ 8*Y^(1-a) := by linarith
    push_cast
    calc
      _ ≤ (8*Y^(1-a))*(2*Y^a) := mul_le_mul hm'' hn' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [show (8*Y^(1-a))*(2*Y^a) = 16*(Y^(1-a)*Y^a) by ring,hmul]
  · simp only [dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith

private theorem strong_log_cube :
    ∀ᶠ Y : ℝ in atTop, ∀ S : ℕ, (1:ℝ) ≤ S → (S:ℝ) ≤ Y →
      (1+log (S:ℝ))^3 ≤ 8*Y^(1/1000:ℝ) := by
  have hh := (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1/1000)).bound zero_lt_one
  filter_upwards [hh,eventually_ge_atTop (Real.exp 1)] with Y h hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
  have hL : 1 ≤ log Y := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  have hlog := show (log Y)^3 ≤ Y^(1/1000:ℝ) from by
    norm_cast at h
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (log Y)^3),
      abs_of_nonneg (Real.rpow_nonneg hY0.le _),one_mul] using h
  intro S hs hsY
  have hL' := Real.log_le_log (by linarith : (0:ℝ) < S) hsY
  have hS := Real.log_nonneg hs
  calc
    _ ≤ (2*log Y)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    _ = 8*(log Y)^3 := by ring
    _ ≤ _ := by gcongr

/-- The exact diagonal of the signed nonzero operator on the strong box
costs at most the required logarithmic budget, uniformly at M and 2M. -/
theorem strong_diagonal_log62 :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ, 1/10 ≤ a → a ≤ 14/100 → ∀ M : ℝ,
      Y^(1-a) ≤ M → M ≤ 2*Y^(1-a) → ∀ g : ℕ → ℂ,
      (∀ s ∈ Icc 1 ⌊Y^(468/1000:ℝ)⌋₊, ‖g s‖ ≤ 1) → ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖diagonalSignedNonzero (TwinH2.boxPrimes (Y^a)) (strongHighModuli Y)
        ⌊Y^(97/1000:ℝ)⌋₊ ⌊Y^(468/1000:ℝ)⌋₊ g keep M‖ ≤ Y^(1+a)/(log Y)^62 := by
  let e : ℝ := 1/1000
  have he : 0 < e := by norm_num [e]
  obtain ⟨C,hC,hbound⟩ := diagonalSignedNonzero_le he
  let K := 2*(10*C*(16:ℝ)^e+16*|dyadicCutoffMass|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hp := power_gap_log_saving (ε := 2/1000) (K := K) (by norm_num) hK 62
  filter_upwards [hp,strong_log_cube,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually_ge_atTop 2,
    eventually_ge_atTop (Real.exp 1)] with Y hpay hlog hshort hY
  have hY1 : 1 ≤ Y := (le_of_lt (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1))).trans hY
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hL : 1 ≤ log Y := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  intro a ha hA M hM₁ hM₂ g hg keep
  let R := ⌊Y^(97/1000:ℝ)⌋₊
  let S := ⌊Y^(468/1000:ℝ)⌋₊
  have hS₀ : 1 ≤ S := Nat.le_floor (by simpa using Real.one_le_rpow hY1 (by norm_num : (0:ℝ)≤468/1000))
  have hS₁ : (S:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le _)).trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (468:ℝ)/1000≤1))
  have hR : (R:ℝ) ≤ Y^(97/1000:ℝ) := Nat.floor_le (Real.rpow_nonneg hY0.le _)
  have hM := (Real.rpow_pos_of_pos hY0 (1-a)).trans_le hM₁
  have hs := strong_support hY1 ha hA hshort hM₁ hM₂
  have hP := TwinH2.boxPrimes_card_le_twice (Real.rpow_nonneg hY0.le a)
  have hB := hbound (TwinH2.boxPrimes (Y^a)) (strongHighModuli Y) R S g keep M (16*Y) hM
    (by positivity) hs.1 hs.2.1 (strongHighModuli_odd Y) hg
  have hB' : ‖diagonalSignedNonzero (TwinH2.boxPrimes (Y^a)) (strongHighModuli Y) R S g keep M‖ ≤
      (2*Y^a)*(Y^(97/1000:ℝ))*
        ((10*Y^(1-a))*C*((16*Y)^e)+(2*Y^(1-a))*|dyadicCutoffMass| * (8*Y^e)) := by
    apply hB.trans
    have hlog' := hlog S (by exact_mod_cast hS₀) hS₁
    have hLn : 0 ≤ 1+log (S:ℝ) := by have := Real.log_nonneg (show (1:ℝ)≤S by exact_mod_cast hS₀); linarith
    gcongr
    all_goals first | exact hP | exact hR | exact hs.2.2
  have hpow : Y^a*Y^(97/1000:ℝ)*Y^(1-a)*Y^e = Y^(1+98/1000:ℝ) := by
    rw [← Real.rpow_add hY0,← Real.rpow_add hY0,← Real.rpow_add hY0]
    congr 1; dsimp only [e]; ring
  have heq : (2*Y^a)*(Y^(97/1000:ℝ))*
      ((10*Y^(1-a))*C*((16*Y)^e)+(2*Y^(1-a))*|dyadicCutoffMass| * (8*Y^e))
      = K*Y^(1+98/1000:ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤16) hY0.le,← hpow]
    dsimp only [K]; ring
  calc
    _ ≤ K*Y^(1+98/1000:ℝ) := hB'.trans_eq heq
    _ ≤ K*Y^(1+a-2/1000) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) hK
    _ ≤ K*Y^(1+a-2/1000)*log Y := le_mul_of_one_le_right (by positivity) hL
    _ ≤ _ := hpay a

#print axioms strong_support
#print axioms strong_diagonal_log62
end TwinH2.Linnik

