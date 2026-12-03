import TwinH2IwaniecProductSharp

/-! A finite Euler-product certificate with C0 = 6603/10000.
This is an upper bound for the same actual sieve density; no numerical
approximation or extra analytic hypothesis is used. -/

open Filter Finset Real
open scoped BigOperators Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace TwinH2.Iwaniec
open AnalyticNumberTheory.Mertens

/-- Exactly the 115 odd primes at most 641; primality and the product are kernel checked. -/
def tighterOddPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641}

theorem tighterOddPrimes_conditions :
    ∀ p ∈ tighterOddPrimes, p.Prime ∧ 2 < p ∧ p ≤ 641 := by
  norm_num [tighterOddPrimes]

/-- A kernel-checked rational finite-product certificate. -/
theorem tighterOddPrimes_product_le :
    (∏ p ∈ tighterOddPrimes, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      (6603 / 10000 : ℝ) := by
  norm_num [tighterOddPrimes]

theorem oddDensity_le_mertens_product_tighter {n : ℕ} {z : ℝ}
    (hn : 641 ≤ n) (hnz : (n : ℝ) < z) :
    oddDensity z ≤ 2 * (6603 / 10000 : ℝ) * primeProduct n :=
  oddDensity_le_mertens_product_of_finite_bound (by omega)
    (fun p hp => ⟨(tighterOddPrimes_conditions p hp).1,
      (tighterOddPrimes_conditions p hp).2.1,
      (tighterOddPrimes_conditions p hp).2.2.trans hn⟩)
    tighterOddPrimes_product_le hnz

/-- Exact leading upper constant for the actual strict real sieve cutoff. -/
theorem eventually_oddDensity_log_upper_tighter {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop,
      oddDensity z * log z ≤
        2 * (6603 / 10000 : ℝ) * exp (-Real.eulerMascheroniConstant) + δ := by
  have h := mertens_floor_half_log_tendsto.const_mul (2 * (6603 / 10000 : ℝ))
  have he := h.eventually_lt_const (by linarith :
    2 * (6603 / 10000 : ℝ) * exp (-Real.eulerMascheroniConstant) <
      2 * (6603 / 10000 : ℝ) * exp (-Real.eulerMascheroniConstant) + δ)
  filter_upwards [he, eventually_ge_atTop (1284 : ℝ)] with z hz hz1284
  have hz0 : 0 < z := by linarith
  have hn : 641 ≤ ⌊z / 2⌋₊ := Nat.le_floor (by linarith)
  have hnz : (⌊z / 2⌋₊ : ℝ) < z :=
    (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans_lt (by linarith)
  have hh := mul_le_mul_of_nonneg_right (oddDensity_le_mertens_product_tighter hn hnz)
    (Real.log_nonneg (by linarith : 1 ≤ z))
  exact hh.trans (by simpa only [mul_assoc] using hz.le)


/-- Choose the F(2) perturbation before the scale so that the actual product
has the desired H2 box main coefficient. -/
theorem exists_odd_density_F2_main_tighter {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ Y : ℝ in atTop,
      oddDensity (Real.sqrt (Y ^ θ)) * (exp Real.eulerMascheroniConstant + τ) ≤
        (4 * (6603 / 10000 : ℝ) / θ + δ) / log Y := by
  let A : ℝ := 2 * (6603 / 10000 : ℝ) * exp (-Real.eulerMascheroniConstant)
  let f : ℝ → ℝ := fun t => (2 / θ) * (A + t) *
    (exp Real.eulerMascheroniConstant + t)
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hf0 : f 0 = 4 * (6603 / 10000 : ℝ) / θ := by
    dsimp [f, A]
    rw [Real.exp_neg]
    field_simp [hθ.ne', (Real.exp_pos Real.eulerMascheroniConstant).ne']
    <;> ring
  have he := hc.eventually (gt_mem_nhds (lt_add_of_pos_right (f 0) hδ))
  obtain ⟨τ, hτ, _, hpay⟩ :=
    ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).and he).exists_gt
  rw [hf0] at hpay
  refine ⟨τ, hτ, ?_⟩
  have ht : Tendsto (fun Y : ℝ => Real.sqrt (Y ^ θ)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_rpow_atTop hθ)
  filter_upwards [ht.eventually (eventually_oddDensity_log_upper_tighter hτ),
    eventually_gt_atTop (1 : ℝ)] with Y hV hY
  have hY0 : 0 < Y := zero_lt_one.trans hY
  have hlog : 0 < log Y := Real.log_pos hY
  apply (le_div_iff₀ hlog).mpr
  calc
    _ = (2 / θ) * (oddDensity (Real.sqrt (Y ^ θ)) *
        log (Real.sqrt (Y ^ θ))) * (exp Real.eulerMascheroniConstant + τ) := by
      rw [Real.log_sqrt (Real.rpow_nonneg hY0.le _), Real.log_rpow hY0]
      field_simp [hθ.ne']
      <;> ring
    _ ≤ (2 / θ) * (A + τ) * (exp Real.eulerMascheroniConstant + τ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV (by positivity)) (by positivity)
    _ ≤ _ := hpay.le

end TwinH2.Iwaniec

#print axioms TwinH2.Iwaniec.tighterOddPrimes_product_le
#print axioms TwinH2.Iwaniec.eventually_oddDensity_log_upper_tighter
#print axioms TwinH2.Iwaniec.exists_odd_density_F2_main_tighter
