import H2QCommonPrimitive

/-! Logarithmic constants for the proved common-u primitive-character large sieve.
No regularity assumption is imposed on the common coefficient sequence. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve

theorem largeSieveBound_reciprocal_log (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    largeSieveBound N (1/T) ≤
      (N:ℝ)+(2*(Real.log T/Real.log 2)+14)*T := by
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) hT
  have hlog : 0 ≤ Real.log T/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hc := (Nat.ceil_lt_add_one hlog).le
  rw [largeSieveBound,one_div_one_div,div_div_eq_mul_div,div_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hT0.le)

/-- Explicit (N/(uV)+V\log(uV)) cost before multiplying by coefficient energy. -/
theorem common_primitive_dyadic_block_log {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hbound := largeSieveBound_reciprocal_log N hT
  calc
    _ ≤ (1/((u:ℝ)*V)) *
        (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) :=
      common_primitive_dyadic_block hu hV a M N
    _ ≤ (1/((u:ℝ)*V)) *
        (((N:ℝ)+(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)*
          ((u:ℝ)*(2*(V:ℝ))^2)) *
          ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbound (by positivity)) (by positivity)
    _ = _ := by
      field_simp [huR.ne',hVR.ne']
      <;> ring

/-- For unit-bounded common coefficients the cost is (N^2/(uV)+NV\log(uV)).
This applies to the original short-prime indicator without discarding the common-u saving. -/
theorem common_primitive_dyadic_unit_bound {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (N:ℝ)^2/((u:ℝ)*V) +
        4*(N:ℝ)*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hu1 : 1 ≤ (u:ℝ) := by exact_mod_cast hu
  have hV1 : 1 ≤ (V:ℝ) := by exact_mod_cast hV
  have hT : 1 ≤ (u:ℝ)*(2*(V:ℝ))^2 := by nlinarith [sq_nonneg ((V:ℝ)-1)]
  have hlog : 0 ≤ Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg hT) (Real.log_pos (by norm_num)).le
  have hmass : (∑ n ∈ Ioc M (M+N), ‖a n‖^2) ≤ (N:ℝ) := by
    calc
      _ ≤ ∑ n ∈ Ioc M (M+N), (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        nlinarith [ha n hn,norm_nonneg (a n)]
      _ = _ := by simp
  calc
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 :=
      common_primitive_dyadic_block_log hu hV a M N
    _ ≤ ((N:ℝ)/((u:ℝ)*V) +
        4*(V:ℝ)*(2*(Real.log ((u:ℝ)*(2*(V:ℝ))^2)/Real.log 2)+14)) * (N:ℝ) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = _ := by ring

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_primitive_dyadic_block_log
#print axioms TwinH2.CommonModulusLS.common_primitive_dyadic_unit_bound
