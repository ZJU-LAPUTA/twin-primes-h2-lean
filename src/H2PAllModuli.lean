import H2PFinite
import TwinH2PrimeDistribution

/-!
Uniform short-prime Siegel--Walfisz input with auxiliary coprimality.
The modulus and the auxiliary integer are quantified after one common constant
and one common threshold.  The small-modulus estimate comes from the pinned
Bombieri--Vinogradov theorem; the remaining moduli use elementary counting.
-/

open Filter Finset
open scoped BigOperators

namespace TwinH2.PrimeConditions

theorem five_sixths_le_log_quotient {x A : ℝ} (hx : 1 < x)
    (hlog : (Real.log x)^A ≤ x^(1/6 : ℝ)) :
    x^(5/6 : ℝ) ≤ x / (Real.log x)^A := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx) _
  apply (le_div_iff₀ hl).2
  calc
    x^(5/6 : ℝ) * (Real.log x)^A ≤ x^(5/6 : ℝ) * x^(1/6 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

/-- Centered prime counts are SW uniformly over every positive modulus. -/
theorem centered_prime_endpoint_all_moduli {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 0 < q →
      ∀ r : ℕ, r.Coprime q →
      |centeredPrimeEndpoint x q r| ≤ C*x/(Real.log x)^A := by
  obtain ⟨C, hC, hsmall⟩ := prime_residue_endpoint hA
  refine ⟨C+4, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1/6)] with x hx hlog
  intro q hq r hr
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hl : 0 < (Real.log x)^A := Real.rpow_pos_of_pos (Real.log_pos hx1) _
  have hpower := five_sixths_le_log_quotient hx1 hlog
  by_cases hqsmall : (q:ℝ) ≤ x^(1/3 : ℝ)
  · have hs := hsmall x hx q hq hqsmall (ZMod.unitOfCoprime r hr)
    rw [← ordinaryDefect_endpoint hx0.le hr] at hs
    have hqbound : (q:ℝ) ≤ x / (Real.log x)^A :=
      hqsmall.trans ((Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)).trans hpower)
    calc
      _ ≤ |ordinaryDefect (endpointPrimes x) q r| + q :=
        centeredPrimeEndpoint_le_ordinary hq
      _ ≤ C*x/(Real.log x)^A + x/(Real.log x)^A := add_le_add hs hqbound
      _ = (C+1)*x/(Real.log x)^A := by ring
      _ ≤ (C+4)*x/(Real.log x)^A :=
        div_le_div_of_nonneg_right (by nlinarith) hl.le
  · have hlarge : x^(1/3 : ℝ) ≤ (q:ℝ) := le_of_lt (lt_of_not_ge hqsmall)
    calc
      _ ≤ x/q + 1 + 2*x/Real.sqrt q := centeredPrimeEndpoint_trivial hx0.le hq
      _ ≤ 4*x^(5/6 : ℝ) := large_modulus_scalar hx1.le hq hlarge
      _ ≤ 4*(x/(Real.log x)^A) := mul_le_mul_of_nonneg_left hpower (by norm_num)
      _ ≤ (C+4)*(x/(Real.log x)^A) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (C+4)*x/(Real.log x)^A := by ring

/-- Arbitrary interval endpoints in one dyadic box share the same SW constant. -/
theorem centered_prime_interval_all_moduli {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q : ℕ, 0 < q → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ shortPrimeInterval u v, classDefect q r p| ≤ C*T/(Real.log T)^A := by
  obtain ⟨C, hC, he⟩ := centered_prime_endpoint_all_moduli hA
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 he
  refine ⟨4*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max T₀ 3)] with T hT
  have hT0 : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hTpos : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hpT : 0 < (Real.log T)^A := Real.rpow_pos_of_pos hlogT _
  have hscale (x : ℝ) (hx : T ≤ x) (hx2 : x ≤ 2*T) :
      C*x/(Real.log x)^A ≤ 2*C*T/(Real.log T)^A := by
    have hx0 : 0 ≤ x := hTpos.le.trans hx
    have hlogx : Real.log T ≤ Real.log x := Real.log_le_log hTpos hx
    have hpow : (Real.log T)^A ≤ (Real.log x)^A :=
      Real.rpow_le_rpow hlogT.le hlogx (by linarith)
    calc
      _ ≤ C*x/(Real.log T)^A :=
        div_le_div_of_nonneg_left (by positivity) hpT hpow
      _ ≤ C*(2*T)/(Real.log T)^A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 hC.le) hpT.le
      _ = _ := by ring
  intro u v hTu huv hvT q hq r hr
  have hu := (hT₀ u (hT0.trans hTu) q hq r hr).trans (hscale u hTu (huv.trans hvT))
  have hv := (hT₀ v (hT0.trans (hTu.trans huv)) q hq r hr).trans
    (hscale v (hTu.trans huv) hvT)
  rw [centeredPrimeInterval_eq_sub huv]
  calc
    _ ≤ |centeredPrimeEndpoint v q r| + |centeredPrimeEndpoint u q r| := abs_sub _ _
    _ ≤ 2*C*T/(Real.log T)^A + 2*C*T/(Real.log T)^A := add_le_add hv hu
    _ = _ := by ring

/-- The all-modulus, auxiliary-coprimality SW estimate required for short primes. -/
theorem prime_interval_siegelWalfisz {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C, hC, hinterval⟩ := centered_prime_interval_all_moduli hA
  refine ⟨C+1, by linarith, ?_⟩
  filter_upwards [hinterval, eventually_ge_atTop (3:ℝ),
    log_rpow_le_rpow_eventually A (by norm_num : (0:ℝ)<1)] with T hT hT3 hlog
  intro u v hTu huv hvT q d hq hd r hr
  have hlogT : 0 < (Real.log T)^A :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hbase : 1 ≤ T/(Real.log T)^A := by
    apply (le_div_iff₀ hlogT).2
    simpa only [one_mul, Real.rpow_one] using hlog
  have hτ : (1:ℝ) ≤ d.divisors.card := by exact_mod_cast divisors_card_pos hd.ne'
  have hω : (d.primeFactors.card : ℝ) ≤ d.divisors.card := by
    exact_mod_cast primeFactors_card_le_divisors_card hd.ne'
  have he := siegelWalfisz_auxiliary (shortPrimeInterval u v)
    (fun p hp => endpointPrimes_prime (Finset.mem_sdiff.mp hp).1) hq hd.ne' r
  have hc := hT u v hTu huv hvT q hq r hr
  calc
    _ ≤ |∑ p ∈ shortPrimeInterval u v, classDefect q r p| + d.primeFactors.card := he
    _ ≤ C*T/(Real.log T)^A + (d.divisors.card : ℝ) := add_le_add hc hω
    _ ≤ C*(T/(Real.log T)^A)*(d.divisors.card : ℝ) +
        (T/(Real.log T)^A)*(d.divisors.card : ℝ) := by
      apply add_le_add
      · have hmul := mul_le_mul_of_nonneg_left hτ
          (mul_nonneg hC.le (by linarith : 0 ≤ T/(Real.log T)^A))
        simpa only [mul_one, mul_div_assoc] using hmul
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hbase
          (Nat.cast_nonneg d.divisors.card)
    _ = (C+1)*T*(d.divisors.card : ℝ)/(Real.log T)^A := by ring

/-- No restriction on the requested logarithmic power is needed. -/
theorem prime_interval_siegelWalfisz_any_power (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      |∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          classDefect q r p| ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := prime_interval_siegelWalfisz (A := max 1 A) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (3:ℝ)] with T hT hlog hT3
  intro u v hTu huv hvT q d hq hd r hr
  have hp : (Real.log T)^A ≤ (Real.log T)^(max 1 A) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)
  exact (hT u v hTu huv hvT q d hq hd r hr).trans
    (div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith : 0 < Real.log T) A) hp)

/-- The same finite discrepancy as a complex-valued sum. -/
theorem prime_interval_siegelWalfisz_complex (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ u v : ℝ, T ≤ u → u ≤ v → v ≤ 2*T →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤ C*T*(d.divisors.card : ℝ)/(Real.log T)^A := by
  obtain ⟨C,hC,h⟩ := prime_interval_siegelWalfisz_any_power A
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro u v hTu huv hvT q d hq hd r hr
  simpa only [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] using
    hT u v hTu huv hvT q d hq hd r hr

#print axioms prime_interval_siegelWalfisz_complex
#check prime_interval_siegelWalfisz_complex

#print axioms centered_prime_endpoint_all_moduli
#print axioms centered_prime_interval_all_moduli
#print axioms prime_interval_siegelWalfisz
#check prime_interval_siegelWalfisz

end TwinH2.PrimeConditions
