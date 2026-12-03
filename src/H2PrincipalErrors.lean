import H2PrincipalBudget
import H2LinnikModeSums

/-! Payment of the actual complex common-q principal residual, with both
modulus carriers, arbitrary pair restriction, and the original prime set. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology

namespace TwinH2.Linnik

private theorem nat_Icc_one_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext n
  simp only [mem_Icc,mem_Ioc]
  omega

theorem principal_pair_sum_arithmetic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M →
      ∀ P D : Finset ℕ, ∀ R S : ℝ, 1 ≤ R → 1 ≤ S →
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ r ∈ Icc 1 ⌊S⌋₊, ‖g r‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum P D ⌊R⌋₊ ⌊S⌋₊ g keep (principalPairRemainder M)‖ ≤
        C*(P.card:ℝ)^2*
          (2*R*S*(1+log R)^3*(1+log S)^4+(1+log R)^16*(1+log S)^8) := by
  obtain ⟨C,hC,hpoint⟩ := principalPairRemainder_uniform
  refine ⟨C,hC,fun M hM P D R S hR hS hD g hg keep => ?_⟩
  let B : ℕ → ℕ → ℝ := fun d1 d2 =>
    C*((d2.divisors.card:ℝ)/(d2.totient:ℝ)+(d1.divisors.card:ℝ)/(d1.totient:ℝ)+
      ((d1*d2).divisors.card:ℝ)/((d1.totient:ℝ)*(d2.totient:ℝ)))
  have hB : ∀ d1 d2, 0 ≤ B d1 d2 := fun d1 d2 => by dsimp [B]; positivity
  have hF : ∀ d1 ∈ D, ∀ d2 ∈ D, ∀ n1 ∈ P, ∀ n2 ∈ P,
      |principalPairRemainder M d1 d2 n1 n2| ≤ B d1 d2 := by
    intro d1 hd1 d2 hd2 n1 hn1 n2 hn2
    exact hpoint M hM d1 d2 n1 n2 (hD d1 hd1).1 (hD d2 hd2).1
      (hD d1 hd1).2 (hD d2 hd2).2
  calc
    _ ≤ (P.card:ℝ)^2*
        ∑ q ∈ Icc 1 ⌊R⌋₊, ∑ r ∈ Icc 1 ⌊S⌋₊, ∑ s ∈ Icc 1 ⌊S⌋₊,
          (q:ℝ)*B (q*r) (q*s) :=
      commonWeightedPairSum_norm_le P D ⌊R⌋₊ ⌊S⌋₊ g keep
        (principalPairRemainder M) B hg hB hF
    _ = C*(P.card:ℝ)^2*
        (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
          (q:ℝ)*(
            ((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)+
            ((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)+
            (((q*r)*(q*s)).divisors.card:ℝ)/
              (((q*r).totient:ℝ)*((q*s).totient:ℝ)))) := by
      simp only [nat_Icc_one_eq_Ioc,mul_sum]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro s hs
      dsimp [B]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (common_principal_arithmetic_sum hR hS)
      (mul_nonneg hC.le (sq_nonneg _))

theorem principal_pair_sum_log_sixtytwo :
    ∀ᶠ Y : ℝ in atTop, ∀ a r s : ℝ,
      a ≤ 21/100 → 0 ≤ r → 0 ≤ s → r+s ≤ 73/128 →
      ∀ M : ℝ, 0 < M → ∀ D : Finset ℕ,
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) →
      ∀ g : ℕ → ℂ, (∀ n ∈ Icc 1 ⌊Y^s⌋₊, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      ‖commonWeightedPairSum (TwinH2.boxPrimes (Y^a)) D
          ⌊Y^r⌋₊ ⌊Y^s⌋₊ g keep (principalPairRemainder M)‖ ≤
        Y^(1+a)/(log Y)^62 := by
  obtain ⟨C,hC,hbound⟩ := principal_pair_sum_arithmetic_bound
  have he := principal_arithmetic_expression_log_sixtytwo hC.le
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

#print axioms principal_pair_sum_arithmetic_bound
#print axioms principal_pair_sum_log_sixtytwo
end TwinH2.Linnik
