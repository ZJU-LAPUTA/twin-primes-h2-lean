import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Transfer the smooth energy estimate to the rotated signed discrepancy. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- An eventual saving of sixty-two logarithms for the two smooth energy windows. -/
def H1 : Prop :=
  let P (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let one (Q : ℝ) (g : ArithmeticFunction ℂ) :=
    (∀ n : ℕ, Q<n → g n=0) ∧ (∀ n : ℕ, ‖g n‖≤1)
  let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let E (Y u R S M : ℝ) (g : ArithmeticFunction ℂ) : ℝ :=
    ∑ q ∈ Icc 1 ⌊R⌋₊, (q:ℝ) * ∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M) *
      ‖∑ n ∈ P (Y^u), ∑ r ∈ Icc 1 ⌊S⌋₊,
        if q*r∈D Y then g r*(δ (q*r) (m*n):ℂ) else 0‖^2
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
    9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
    let R := Y^(u-1/1000)
    let S := Y^(542/1000-u)
    let M := Y^(a+v)
    ∀ g : ArithmeticFunction ℂ, one S g →
      E Y u R S M g + E Y u R S (2*M) g ≤ C*Y^(1+u)/(log Y)^62

/-- Finite Cauchy–Schwarz bounds the signed discrepancy by the two smooth energies. -/
def H2 : Prop :=
  let P (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let one (Q : ℝ) (g : ArithmeticFunction ℂ) :=
    (∀ n : ℕ, Q<n → g n=0) ∧ (∀ n : ℕ, ‖g n‖≤1)
  let δ (d t : ℕ) : ℝ := (if t%d=2%d then 1 else 0) - (if t.Coprime d then 1 else 0)/(d.totient:ℝ)
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let E (Y u R S M : ℝ) (g : ArithmeticFunction ℂ) : ℝ :=
    ∑ q ∈ Icc 1 ⌊R⌋₊, (q:ℝ) * ∑ m ∈ Icc 0 ⌈3*M⌉₊, B ((m:ℝ)/M) *
      ‖∑ n ∈ P (Y^u), ∑ r ∈ Icc 1 ⌊S⌋₊,
        if q*r∈D Y then g r*(δ (q*r) (m*n):ℂ) else 0‖^2
  let box (Y u a v : ℝ) := (P (Y^u)).product ((P (Y^a)).product (P (Y^v)))
  let tprod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let err (Y u a v : ℝ) (d : ℕ) : ℂ :=
    (((box Y u a v).filter (fun t => tprod t%d=2%d)).card:ℂ) -
    (((box Y u a v).filter (fun t => (tprod t).Coprime d)).card:ℂ)/(d.totient:ℂ)
  ∀ Y u a v R S : ℝ, 0<Y → u+a+v=1 → 1≤R →
    let M := Y^(a+v)
    ∀ f g : ArithmeticFunction ℂ, one R f → one S g →
      ‖∑ d ∈ D Y, (f*g) d*err Y u a v d‖^2 ≤
        16*(1+log R)*Y^(1-u)*(E Y u R S M g + E Y u R S (2*M) g)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro energy cauchy
  obtain ⟨C,hC,henergy⟩ := energy
  refine ⟨8*sqrt C,by positivity,?_⟩
  filter_upwards [henergy,eventually_ge_atTop (exp 1)] with Y he hY
  intro a u v ha hA hu huv hsum f g hf hg
  let R := Y^(u-1/1000)
  let S := Y^(542/1000-u)
  have hY1 : 1<Y := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 := zero_lt_one.trans hY1
  have hlog : 0<log Y := log_pos hY1
  have hlog1 : 1≤log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have hu' : u≤455/1000 := by linarith
  have hR : 1≤R := one_le_rpow hY1.le (by linarith)
  have hlogR : log R ≤ log Y := by
    dsimp only [R]
    rw [log_rpow hY0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show u-1/1000≤1 by linarith) hlog.le
  have hharm : 1+log R ≤ 4*(log Y)^2 := by
    nlinarith [sq_nonneg (log Y-1)]
  have hpower : Y^(1-u)*Y^(1+u)=Y^2 := by
    rw [← rpow_add hY0,show (1-u)+(1+u)=(2:ℝ) by ring,rpow_two]
  have hpay : (1+log R)/(log Y)^62 ≤ 4/(log Y)^60 := by
    apply (div_le_div_iff₀ (pow_pos hlog 62) (pow_pos hlog 60)).mpr
    rw [show (62:ℕ)=60+2 by norm_num,pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hharm (pow_nonneg hlog.le 60)]
  have h₁ := he a u v ha hA hu huv hsum g hg
  have h₂ := cauchy Y u a v R S hY0 hsum hR f g hf hg
  have hcoef : 0≤16*(1+log R)*Y^(1-u) := by
    have := log_nonneg hR
    positivity
  apply le_of_sq_le_sq _ (by positivity : 0≤8*sqrt C*Y/(log Y)^30)
  calc
    _ ≤ 16*(1+log R)*Y^(1-u)*(C*Y^(1+u)/(log Y)^62) :=
      h₂.trans (mul_le_mul_of_nonneg_left h₁ hcoef)
    _ = 16*C*(Y^(1-u)*Y^(1+u))*((1+log R)/(log Y)^62) := by ring
    _ = 16*C*Y^2*((1+log R)/(log Y)^62) := by rw [hpower]
    _ ≤ 16*C*Y^2*(4/(log Y)^60) := mul_le_mul_of_nonneg_left hpay (by positivity)
    _ = (8*sqrt C*Y/(log Y)^30)^2 := by
      simp only [div_pow,mul_pow,Real.sq_sqrt hC]
      ring

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
