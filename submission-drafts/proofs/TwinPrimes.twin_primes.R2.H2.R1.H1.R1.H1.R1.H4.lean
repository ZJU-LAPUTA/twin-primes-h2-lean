import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Logarithmic coordinates of large multiplicative windows. -/
-- Credit: @ZJU-LAPUTA
section
open Real MeasureTheory Set Filter
open scoped BigOperators
namespace TwinH2.BoxSum
abbrev Parameters := ℝ × ℝ × ℝ
end TwinH2.BoxSum
end
section
open Finset Real MeasureTheory Set Filter
open scoped BigOperators
open scoped Classical
namespace TwinH2.BoxSum
noncomputable def halfWeight (p : ℕ) : ℝ := log (p : ℝ)/(p : ℝ) * (1/2)
noncomputable def boxScale (u : Parameters) : ℝ := u.1*u.2.1*u.2.2
def InShellWindow (E X : ℕ) (u : Parameters) : Prop :=
  1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2 ∧
  (E : ℝ) < 8*boxScale u ∧ boxScale u ≤ (X : ℝ)+2 ∧
  boxScale u/2 < (2*u.1)^10 ∧ (boxScale u/2)^2 < (2*u.2.1)^5 ∧ u.2.1 ≤ 2*u.2.2
end TwinH2.BoxSum
end
section
open Finset Real MeasureTheory Set Filter
open scoped BigOperators Topology
open scoped Classical
namespace TwinH2.BoxSum
theorem window_log_bounds {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u) :
    let T := log (boxScale u)
    T = log u.1 + log u.2.1 + log u.2.2 ∧
    T/10-(11/10)*log 2 < log u.1 ∧
    2*T/5-(7/5)*log 2 < log u.2.1 ∧
    log u.2.1 ≤ log u.2.2 + log 2 := by
  obtain ⟨hu1,hu2,hu3,_,_,ha,hb,hbc⟩ := hw
  have ha0 : 0 < u.1 := by linarith
  have hb0 : 0 < u.2.1 := by linarith
  have hc0 : 0 < u.2.2 := by linarith
  have hY : 0 < boxScale u := by unfold boxScale; positivity
  have hA := Real.log_lt_log (by positivity : 0 < boxScale u/2) ha
  have hB := Real.log_lt_log (by positivity : 0 < (boxScale u/2)^2) hb
  have hC := Real.log_le_log hb0 hbc
  rw [Real.log_div hY.ne' (by norm_num), Real.log_pow, Real.log_mul (by norm_num) ha0.ne'] at hA
  rw [Real.log_pow, Real.log_pow, Real.log_div hY.ne' (by norm_num),
    Real.log_mul (by norm_num) hb0.ne'] at hB
  rw [Real.log_mul (by norm_num) hc0.ne'] at hC
  norm_num at hA hB
  dsimp only
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  unfold boxScale
  rw [Real.log_mul (mul_pos ha0 hb0).ne' hc0.ne', Real.log_mul ha0.ne' hb0.ne']
theorem window_balanced {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 40*log 2 ≤ log (boxScale u)) :
    (1/20 : ℝ) ≤ log u.1 / log (boxScale u) ∧
    (1/20 : ℝ) ≤ log u.2.1 / log (boxScale u) ∧
    (1/20 : ℝ) ≤ log u.2.2 / log (boxScale u) ∧
    log u.1 / log (boxScale u) + log u.2.1 / log (boxScale u) +
      log u.2.2 / log (boxScale u) = 1 := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hT : 0 < log (boxScale u) := by linarith
  obtain ⟨hs,ha,hb,hc⟩ := window_log_bounds hw
  refine ⟨(le_div_iff₀ hT).2 (by linarith),
    (le_div_iff₀ hT).2 (by linarith),(le_div_iff₀ hT).2 (by linarith),?_⟩
  rw [← add_div, ← add_div, ← hs, div_self hT.ne']
theorem window_short_exponent {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 400*log 2 ≤ log (boxScale u)) :
    (9/100 : ℝ) ≤ log u.1 / log (boxScale u) ∧
      log u.1 / log (boxScale u) ≤ (21/100 : ℝ) := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hT : 0 < log (boxScale u) := by linarith
  obtain ⟨hs,ha,hb,hc⟩ := window_log_bounds hw
  exact ⟨(le_div_iff₀ hT).2 (by linarith), (div_le_iff₀ hT).2 (by linarith)⟩
theorem window_large_exponents {E X : ℕ} {u : Parameters} (hw : InShellWindow E X u)
    (hlarge : 400*log 2 ≤ log (boxScale u)) {e : ℝ} (he : e ∈ Set.Icc (0 : ℝ) (log 2)) :
    (39/100 : ℝ) ≤ log u.2.1/(log (boxScale u)+e) ∧
      (39/100 : ℝ) ≤ log u.2.2/(log (boxScale u)+e) := by
  have hk : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  have hden : 0 < log (boxScale u)+e := by linarith [he.1]
  obtain ⟨_,_,hb,hc⟩ := window_log_bounds hw
  exact ⟨(le_div_iff₀ hden).2 (by linarith [he.2]),
    (le_div_iff₀ hden).2 (by linarith [he.2])⟩
end TwinH2.BoxSum
end

open Finset Real Filter
open scoped Classical BigOperators Topology
open TwinH2.BoxSum

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1.H4 := by
  intro T
  obtain ⟨N,hN⟩ := exists_nat_ge (max T (exp (400*log 2)))
  have grow (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      have hp : 0<2^n := by positivity
      omega
  filter_upwards [eventually_ge_atTop (8*N)] with n hn
  intro u hw
  change InShellWindow ((2:ℕ)^(2^n)) ((2:ℕ)^(2^(n+1))) u at hw
  let Y := boxScale u
  have hprev : 8*(N:ℝ)≤(((2:ℕ)^(2^n):ℕ):ℝ) := by
    exact_mod_cast hn.trans ((grow n).trans (grow (2^n)))
  have hwr := hw.2.2.2.1
  have hNY : (N:ℝ)≤Y := by change _ ≤ boxScale u; linarith
  have hYbig := ((le_max_right T (exp (400*log 2))).trans hN).trans hNY
  have hYpos : 0<Y := (Real.exp_pos _).trans_le hYbig
  have hTbig : 400*log 2≤log Y := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos (400*log 2)) hYbig)
  have hlog : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have hTpos : 0<log Y := by linarith
  have hY1 : 1<Y := by
    by_contra! h
    linarith [Real.log_nonpos hYpos.le h]
  have ⟨_,_,_,hs⟩ := window_balanced hw (by dsimp only [Y] at hTbig; linarith)
  have hlarge := window_large_exponents hw hTbig (e:=0) ⟨le_rfl,hlog.le⟩
  rw [add_zero] at hlarge
  obtain ⟨hlo,hhi⟩ := window_short_exponent hw hTbig
  have rep (v : ℝ) (hv : 0<v) : Y^(log v/log Y)=v := by
    rw [Real.rpow_def_of_pos hYpos, show log Y*(log v/log Y)=log v by field_simp [hTpos.ne'],
      Real.exp_log hv]
  refine ⟨((le_max_left T _).trans hN).trans hNY,hY1,
    ⟨hlo,hhi,hlarge.1,hlarge.2,hs⟩,?_,?_,?_⟩
  · exact rep _ (by linarith [hw.1])
  · exact rep _ (by linarith [hw.2.1])
  · exact rep _ (by linarith [hw.2.2.1])
