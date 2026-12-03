import H2PrincipalArithmetic
import H2DiagonalBudget

/-! Uniform absorption of the full principal-subtraction arithmetic envelope.
The asymptotic threshold is chosen before all box and split exponents. -/

open Filter Real
open scoped Topology

namespace TwinH2.Linnik

theorem power_gap_polynomial_log_saving {ε K : ℝ}
    (hε : 0 < ε) (hK : 0  ≤  K) (j k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ,
      K*Y^(1+a-ε)*(log Y)^j  ≤  Y^(1+a)/(log Y)^k := by
  have hK1 : 0 < K+1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop ((k+j:ℕ):ℝ) hε).bound
    (by positivity : (0:ℝ)<1/(K+1))
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with Y hh hY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := log_pos hY1
  have hh' : (log Y)^(k+j)  ≤  (1/(K+1))*Y^ε := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hY0.le ε)] using hh
  have hfrac : K*(1/(K+1))  ≤  1 := by
    rw [mul_one_div]
    exact (div_le_one hK1).mpr (by linarith)
  have hp : K*(log Y)^(k+j)  ≤  Y^ε := by
    calc
      _  ≤  K*((1/(K+1))*Y^ε) := mul_le_mul_of_nonneg_left hh' hK
      _ = (K*(1/(K+1)))*Y^ε := by ring
      _  ≤  1*Y^ε := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hY0.le _)
      _ = _ := one_mul _
  intro a
  apply (le_div_iff₀ (pow_pos hL0 k)).mpr
  calc
    _ = Y^(1+a-ε)*(K*(log Y)^(k+j)) := by rw [pow_add]; ring
    _  ≤  Y^(1+a-ε)*Y^ε := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hY0.le _)
    _ = Y^(1+a) := by rw [← Real.rpow_add hY0]; congr 1; ring

theorem principal_arithmetic_expression_le_power {Y a r s C : ℝ}
    (hY : Real.exp 1  ≤  Y) (ha : a  ≤  21/100)
    (hr0 : 0  ≤  r) (hs0 : 0  ≤  s) (hrs : r+s  ≤  73/128) (hC : 0  ≤  C) :
    C*(2*Y^a)^2*
      (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
        (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤ 
      (67109888*C)*Y^(1+a-1/5)*(log Y)^24 := by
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
  have hpow1 : Y^(2*a+r+s)  ≤  Y^(1+a-1/5) :=
    Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith)
  have hpow2 : Y^(2*a)  ≤  Y^(1+a-1/5) :=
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
    _  ≤  1024*C*Y^(1+a-1/5)*(log Y)^24+
        67108864*C*Y^(1+a-1/5)*(log Y)^24 := by
      gcongr
    _ = _ := by ring

theorem principal_arithmetic_expression_log_sixtytwo {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 21/100  →  0 ≤ r  →  0 ≤ s  →  r+s ≤ 73/128  → 
      C*(2*Y^a)^2*
        (2*Y^r*Y^s*(1+log (Y^r))^3*(1+log (Y^s))^4+
          (1+log (Y^r))^16*(1+log (Y^s))^8)  ≤ 
        Y^(1+a)/(log Y)^62 := by
  have he := power_gap_polynomial_log_saving (ε:=1/5) (K:=67109888*C)
    (by norm_num) (by positivity) 24 62
  filter_upwards [he,eventually_ge_atTop (Real.exp 1)] with Y hpay hY
  intro a r s ha hr hs hrs
  exact (principal_arithmetic_expression_le_power hY ha hr hs hrs hC).trans (hpay a)

#print axioms power_gap_polynomial_log_saving
#print axioms principal_arithmetic_expression_log_sixtytwo

end TwinH2.Linnik
