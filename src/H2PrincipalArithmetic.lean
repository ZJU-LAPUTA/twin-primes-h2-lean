import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean
import Mathlib.Data.Finset.NatDivisors

/-!
Global arithmetic budget for the three principal-subtraction errors in the
actual common-q dispersion sum. No coprimality or squarefree assumptions are
used. The two mixed terms cost R*S times logarithms, not R*S^2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

private theorem tau_mul_le (m n : ℕ) :
    ((m*n).divisors.card:ℝ) ≤ (m.divisors.card:ℝ)*(n.divisors.card:ℝ) := by
  exact_mod_cast (show (m*n).divisors.card ≤ m.divisors.card*n.divisors.card by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le)

theorem inv_totient_le_tau_div {n : ℕ} (hn : 0 < n) :
    (1:ℝ)/(n.totient:ℝ) ≤ (n.divisors.card:ℝ)/(n:ℝ) := by
  have hnR : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hφ : (0:ℝ)<n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  apply (div_le_div_iff₀ hφ hnR).mpr
  have h := le_totient_mul_fouvryTau_two n
  rw [fouvryTau_two] at h
  norm_num only [one_mul]
  exact_mod_cast (by simpa only [Nat.mul_comm] using h)

theorem tau_div_totient_le_sq {n : ℕ} (hn : 0 < n) :
    (n.divisors.card:ℝ)/(n.totient:ℝ) ≤ (n.divisors.card:ℝ)^2/(n:ℝ) := by
  have h := mul_le_mul_of_nonneg_left (inv_totient_le_tau_div hn)
    (Nat.cast_nonneg n.divisors.card)
  simpa only [mul_one_div, mul_div_assoc, pow_two] using h

theorem common_mixed_arithmetic_pointwise {q r : ℕ} (hq : 0<q) (hr : 0<r) :
    (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ) ≤
      (q.divisors.card:ℝ)^2*((r.divisors.card:ℝ)^2/(r:ℝ)) := by
  have hq0 : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  have hr0 : (r:ℝ)≠0 := (Nat.cast_pos.mpr hr).ne'
  calc
    _ ≤ (q:ℝ)*((q*r).divisors.card:ℝ)^2/(q*r:ℕ) := by
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left (tau_div_totient_le_sq (Nat.mul_pos hq hr))
          (Nat.cast_nonneg q)
    _ ≤ (q:ℝ)*((q.divisors.card:ℝ)*(r.divisors.card:ℝ))^2/(q*r:ℕ) := by
      gcongr
      exact tau_mul_le q r
    _ = _ := by push_cast; field_simp

theorem common_coprime_arithmetic_pointwise {q r s : ℕ}
    (hq : 0<q) (hr : 0<r) (hs : 0<s) :
    (q:ℝ)*(((q*r)*(q*s)).divisors.card:ℝ)/
      (((q*r).totient:ℝ)*((q*s).totient:ℝ)) ≤
      ((q.divisors.card:ℝ)^4/(q:ℝ))*
        ((r.divisors.card:ℝ)^2/(r:ℝ))*((s.divisors.card:ℝ)^2/(s:ℝ)) := by
  have hqr := Nat.mul_pos hq hr
  have hqs := Nat.mul_pos hq hs
  have ht := tau_mul_le (q*r) (q*s)
  have hi1 := inv_totient_le_tau_div hqr
  have hi2 := inv_totient_le_tau_div hqs
  have hq0 : (q:ℝ)≠0 := (Nat.cast_pos.mpr hq).ne'
  have hr0 : (r:ℝ)≠0 := (Nat.cast_pos.mpr hr).ne'
  have hs0 : (s:ℝ)≠0 := (Nat.cast_pos.mpr hs).ne'
  calc
    _ = (q:ℝ)*(((q*r)*(q*s)).divisors.card:ℝ)*
        (1/((q*r).totient:ℝ))*(1/((q*s).totient:ℝ)) := by ring
    _ ≤ (q:ℝ)*((q*r).divisors.card:ℝ)*((q*s).divisors.card:ℝ)*
        (((q*r).divisors.card:ℝ)/(q*r:ℕ))*
        (((q*s).divisors.card:ℝ)/(q*s:ℕ)) := by
      calc
        _ ≤ (q:ℝ)*(((q*r).divisors.card:ℝ)*((q*s).divisors.card:ℝ))*
            (((q*r).divisors.card:ℝ)/(q*r:ℕ))*
            (((q*s).divisors.card:ℝ)/(q*s:ℕ)) := by
          gcongr
        _ = _ := by ring
    _ = (q:ℝ)*((q*r).divisors.card:ℝ)^2*((q*s).divisors.card:ℝ)^2/
        ((q*r:ℕ)*(q*s:ℕ)) := by ring
    _ ≤ (q:ℝ)*((q.divisors.card:ℝ)*(r.divisors.card:ℝ))^2*
        ((q.divisors.card:ℝ)*(s.divisors.card:ℝ))^2/((q*r:ℕ)*(q*s:ℕ)) := by
      gcongr
      · exact tau_mul_le q r
      · exact tau_mul_le q s
    _ = _ := by push_cast; field_simp

theorem tau_sq_sum_le {R : ℝ} (hR : 1≤R) :
    (∑ n ∈ Ioc 0 ⌊R⌋₊, (n.divisors.card:ℝ)^2) ≤ R*(1+log R)^3 := by
  convert (sum_fouvryTau_sq_le_real (k:=2) (by norm_num) hR) using 1 <;>
    norm_num [fouvryTau_two]

theorem tau_power_recip_sum_le (j : ℕ) {R : ℝ} (hR : 1≤R) :
    (∑ n ∈ Ioc 0 ⌊R⌋₊, (n.divisors.card:ℝ)^j/(n:ℝ)) ≤ (1+log R)^(2^j) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊R⌋₊, (fouvryTau (2^j) n:ℝ)/(n:ℝ) := by
      apply sum_le_sum
      intro n hn
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have h := fouvryTau_pow_le 2 j (mem_Ioc.mp hn).1.ne'
      rw [fouvryTau_two] at h
      exact_mod_cast h
    _ ≤ _ := sum_fouvryTau_div_le_real _ hR

theorem common_mixed_arithmetic_sum {R S : ℝ} (hR : 1≤R) (hS : 1≤S) :
    (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)) ≤
      R*S*(1+log R)^3*(1+log S)^4 := by
  have hLr : 0≤1+log R := by have := log_nonneg hR; linarith
  have hLs : 0≤1+log S := by have := log_nonneg hS; linarith
  have hinner : ∀ q∈Ioc 0 ⌊R⌋₊,
      (∑ s ∈ Ioc 0 ⌊S⌋₊, (q:ℝ)*((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)) ≤
        (q.divisors.card:ℝ)^2*(1+log S)^4 := by
    intro q hq
    calc
      _ ≤ ∑ s ∈ Ioc 0 ⌊S⌋₊,
          (q.divisors.card:ℝ)^2*((s.divisors.card:ℝ)^2/(s:ℝ)) :=
        sum_le_sum (fun s hs => common_mixed_arithmetic_pointwise
          (mem_Ioc.mp hq).1 (mem_Ioc.mp hs).1)
      _ = (q.divisors.card:ℝ)^2*
          (∑ s ∈ Ioc 0 ⌊S⌋₊, (s.divisors.card:ℝ)^2/(s:ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (tau_power_recip_sum_le 2 hS) (sq_nonneg _)
  calc
    _ ≤ ∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ _r ∈ Ioc 0 ⌊S⌋₊,
        (q.divisors.card:ℝ)^2*(1+log S)^4 :=
      sum_le_sum (fun q hq => sum_le_sum (fun _ _ => hinner q hq))
    _ = (⌊S⌋₊:ℝ)*(∑ q ∈ Ioc 0 ⌊R⌋₊, (q.divisors.card:ℝ)^2)*(1+log S)^4 := by
      simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ S*(R*(1+log R)^3)*(1+log S)^4 := by
      gcongr
      · exact Nat.floor_le (by linarith)
      · exact tau_sq_sum_le hR
    _ = _ := by ring

theorem common_coprime_arithmetic_sum {R S : ℝ} (hR : 1≤R) (hS : 1≤S) :
    (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*(((q*r)*(q*s)).divisors.card:ℝ)/
        (((q*r).totient:ℝ)*((q*s).totient:ℝ))) ≤
      (1+log R)^16*(1+log S)^8 := by
  have hLs : 0≤1+log S := by have := log_nonneg hS; linarith
  calc
    _ ≤ ∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
        ((q.divisors.card:ℝ)^4/(q:ℝ))*
          ((r.divisors.card:ℝ)^2/(r:ℝ))*((s.divisors.card:ℝ)^2/(s:ℝ)) :=
      sum_le_sum (fun q hq => sum_le_sum (fun r hr => sum_le_sum (fun s hs =>
        common_coprime_arithmetic_pointwise
          (mem_Ioc.mp hq).1 (mem_Ioc.mp hr).1 (mem_Ioc.mp hs).1)))
    _ = (∑ q ∈ Ioc 0 ⌊R⌋₊, (q.divisors.card:ℝ)^4/(q:ℝ))*
        (∑ r ∈ Ioc 0 ⌊S⌋₊, (r.divisors.card:ℝ)^2/(r:ℝ))*
        (∑ s ∈ Ioc 0 ⌊S⌋₊, (s.divisors.card:ℝ)^2/(s:ℝ)) := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ (1+log R)^16*(1+log S)^4*(1+log S)^4 := by
      gcongr
      · exact tau_power_recip_sum_le 4 hR
      · exact tau_power_recip_sum_le 2 hS
      · exact tau_power_recip_sum_le 2 hS
    _ = _ := by ring

/-- The exact arithmetic envelope for the two mixed and one unit-unit error. -/
theorem common_principal_arithmetic_sum {R S : ℝ} (hR : 1≤R) (hS : 1≤S) :
    (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*(
        ((q*s).divisors.card:ℝ)/((q*s).totient:ℝ)+
        ((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)+
        (((q*r)*(q*s)).divisors.card:ℝ)/
          (((q*r).totient:ℝ)*((q*s).totient:ℝ)))) ≤
      2*R*S*(1+log R)^3*(1+log S)^4+(1+log R)^16*(1+log S)^8 := by
  have h1 := common_mixed_arithmetic_sum hR hS
  have h2 : (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
      (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)) ≤
      R*S*(1+log R)^3*(1+log S)^4 := by
    have he : (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊,
        (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)) =
        (∑ q ∈ Ioc 0 ⌊R⌋₊, ∑ s ∈ Ioc 0 ⌊S⌋₊, ∑ r ∈ Ioc 0 ⌊S⌋₊,
          (q:ℝ)*((q*r).divisors.card:ℝ)/((q*r).totient:ℝ)) := by
      apply sum_congr rfl
      intro q _
      exact sum_comm
    rw [he]
    exact h1
  have h3 := common_coprime_arithmetic_sum hR hS
  simp only [mul_add, sum_add_distrib] at ⊢
  simp only [mul_div_assoc] at h1 h2 h3
  linarith

#print axioms common_principal_arithmetic_sum
#print axioms common_mixed_arithmetic_pointwise
#print axioms common_coprime_arithmetic_pointwise

end TwinH2.Linnik
