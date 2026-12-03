import H2ClassicalScalar
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-!
# Paying arbitrary divisor weights by a proved reciprocal second moment

The imported divisor moment is the literal ordered divisor function, with
no squarefree restriction. The only error-sequence inputs are its ordinary
mass and an elementary pointwise totient envelope.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.CharacterBilinear

theorem tau_second_moment (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ q ∈ Icc 1 Q, ((q.divisors.card : ℝ) ^ 2) / q.totient) ≤
      (1 + Real.log Q) ^ 8 := by
  have hi : Ioc 0 Q = Icc 1 Q := by ext q; simp only [mem_Ioc, mem_Icc]; omega
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (fouvryTau 4 q : ℝ) / q.totient := by
      apply sum_le_sum
      intro q hq
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have h := fouvryTau_sq_le 2 q
      rw [fouvryTau_two] at h
      norm_num only [show (2 : ℕ) ^ 2 = 4 by norm_num] at h
      exact_mod_cast h
    _ ≤ _ := by
      have h := sum_fouvryTau_div_totient_le_real 4
        (x := (Q : ℝ)) (by exact_mod_cast hQ)
      simpa only [Nat.floor_natCast, hi, show 2 * 4 = 8 by norm_num] using h

/-- The divisor-weighted mass follows from the ordinary mass and phi(q) E(q)
≤ X. The carrier may be any subset of positive moduli up to Q. -/
theorem tau_weighted_sq_le (Q : ℕ) (S : Finset ℕ) (E : ℕ → ℝ) (X : ℝ)
    (hQ : 1 ≤ Q) (hS : S ⊆ Icc 1 Q) (hX : 0 ≤ X)
    (hE : ∀ q ∈ S, 0 ≤ E q)
    (henv : ∀ q ∈ S, (q.totient : ℝ) * E q ≤ X) :
    (∑ q ∈ S, (q.divisors.card : ℝ) * E q) ^ 2 ≤
      (1 + Real.log Q) ^ 8 * (X * ∑ q ∈ S, E q) := by
  let u : ℕ → ℝ := fun q => (q.divisors.card : ℝ) / Real.sqrt q.totient
  let v : ℕ → ℝ := fun q => Real.sqrt q.totient * E q
  have hphi (q : ℕ) (hq : q ∈ S) : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q from (mem_Icc.mp (hS hq)).1)
  have huv : (∑ q ∈ S, (q.divisors.card : ℝ) * E q) = ∑ q ∈ S, u q * v q := by
    apply sum_congr rfl
    intro q hq
    have hs : Real.sqrt (q.totient : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (hphi q hq)
    dsimp [u, v]
    field_simp
  have hu : (∑ q ∈ S, u q ^ 2) = ∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / q.totient := by
    apply sum_congr rfl
    intro q hq
    dsimp [u]
    rw [div_pow, Real.sq_sqrt (hphi q hq).le]
  have hv : (∑ q ∈ S, v q ^ 2) ≤ X * ∑ q ∈ S, E q := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    calc
      v q ^ 2 = ((q.totient : ℝ) * E q) * E q := by
        dsimp [v]
        rw [mul_pow, Real.sq_sqrt (hphi q hq).le]
        ring
      _ ≤ X * E q := mul_le_mul_of_nonneg_right (henv q hq) (hE q hq)
  have hm : (∑ q ∈ S, (q.divisors.card : ℝ) ^ 2 / q.totient) ≤
      (1 + Real.log Q) ^ 8 := by
    apply (sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => by positivity)).trans
    exact tau_second_moment Q hQ
  rw [huv]
  calc
    _ ≤ (∑ q ∈ S, u q ^ 2) * ∑ q ∈ S, v q ^ 2 := sum_mul_sq_le_sq_mul_sq S u v
    _ ≤ (∑ q ∈ S, u q ^ 2) * (X * ∑ q ∈ S, E q) :=
      mul_le_mul_of_nonneg_left hv (sum_nonneg (fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [hu]
      exact mul_le_mul_of_nonneg_right hm (mul_nonneg hX (sum_nonneg hE))

/-- An ordinary saving 2*A+8 pays the full tau weight. Constants are fixed
before Y, Q, the carrier, or the error sequence. -/
theorem tau_weighted_log_saving (A D U : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Y : ℝ) (Q : ℕ) (S : Finset ℕ) (E : ℕ → ℝ),
      Real.exp 1 ≤ Y → 1 ≤ Q → (Q : ℝ) ≤ Y → S ⊆ Icc 1 Q →
      (∀ q ∈ S, 0 ≤ E q) →
      (∀ q ∈ S, (q.totient : ℝ) * E q ≤ D * Y) →
      (∑ q ∈ S, E q) ≤ U * Y / (Real.log Y) ^ (2 * A + 8) →
      (∑ q ∈ S, (q.divisors.card : ℝ) * E q) ≤ K * Y / (Real.log Y) ^ A := by
  refine ⟨16 * Real.sqrt (D * U) + 1, by positivity, ?_⟩
  intro Y Q S E hY hQ hQY hS hE henv hmass
  have hY0 : 0 < Y := (Real.exp_pos 1).trans_le hY
  have hL1 : 1 ≤ Real.log Y := by
    simpa using Real.log_le_log (Real.exp_pos 1) hY
  have hL : 0 < Real.log Y := by linarith
  have hlogQ0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
  have hlogQ : Real.log (Q : ℝ) ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast (show 0 < Q by omega)) hQY
  have h8 : (1 + Real.log (Q : ℝ)) ^ 8 ≤ (2 * Real.log Y) ^ 8 := by
    gcongr
    linarith
  have hsum : 0 ≤ ∑ q ∈ S, E q := sum_nonneg hE
  have hcs := tau_weighted_sq_le Q S E (D * Y) hQ hS (by positivity) hE henv
  have hp : (Real.log Y) ^ (2 * A + 8) = ((Real.log Y) ^ A) ^ 2 * (Real.log Y) ^ 8 := by
    rw [Real.rpow_add hL, show 2 * A = A * 2 by ring,
      Real.rpow_mul hL.le, Real.rpow_two, Real.rpow_ofNat]
  have hmajor : (∑ q ∈ S, (q.divisors.card : ℝ) * E q) ^ 2 ≤
      (16 * Real.sqrt (D * U) * (Y / (Real.log Y) ^ A)) ^ 2 := by
    calc
      _ ≤ (1 + Real.log Q) ^ 8 * ((D * Y) * ∑ q ∈ S, E q) := hcs
      _ ≤ (2 * Real.log Y) ^ 8 * ((D * Y) * (U * Y / (Real.log Y) ^ (2 * A + 8))) := by
        exact mul_le_mul h8 (mul_le_mul_of_nonneg_left hmass (by positivity))
          (by positivity) (by positivity)
      _ = (16 * Real.sqrt (D * U) * (Y / (Real.log Y) ^ A)) ^ 2 := by
        rw [hp]
        simp only [mul_pow, Real.sq_sqrt (mul_nonneg hD hU)]
        field_simp [hL.ne', (Real.rpow_pos_of_pos hL A).ne']
        ring
  have hfinal := le_of_sq_le_sq hmajor (show 0 ≤ 16 * Real.sqrt (D * U) *
    (Y / (Real.log Y) ^ A) by positivity)
  have hratio : 0 ≤ Y / (Real.log Y) ^ A := by positivity
  calc
    _ ≤ 16 * Real.sqrt (D * U) * (Y / (Real.log Y) ^ A) := hfinal
    _ ≤ (16 * Real.sqrt (D * U) + 1) * (Y / (Real.log Y) ^ A) := by nlinarith
    _ = _ := by ring

#print axioms tau_second_moment
#print axioms tau_weighted_sq_le
#print axioms tau_weighted_log_saving

end TwinH2.CharacterBilinear
