import TwinH2IwaniecProduct

/-! A stronger finite Euler certificate, independent of the checked 73/128
branch. The analytic Mertens limits are reused unchanged. No new distribution
or Euler-product-limit hypothesis is introduced. -/

open Filter Finset Real
open scoped BigOperators Topology

namespace TwinH2.Iwaniec

open AnalyticNumberTheory.Mertens

private theorem odd_factor_bounds_sharp {p : ℕ} (hp : 2 < p) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)),
    sub_le_self _ (div_nonneg (by norm_num) hd.le)⟩

private theorem twin_factor_bounds_sharp (p : ℕ) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧
      1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
  by_cases hp : p = 1
  · simp [hp]
  have hd : 1 ≤ ((p : ℝ) - 1) ^ 2 := by
    by_cases hz : p = 0
    · norm_num [hz]
    have hnat : 2 ≤ p := by omega
    have hreal : (2 : ℝ) ≤ p := by exact_mod_cast hnat
    nlinarith
  have hd0 : 0 < ((p : ℝ) - 1) ^ 2 := zero_lt_one.trans_le hd
  exact ⟨sub_nonneg.mpr ((div_le_one hd0).mpr hd), sub_le_self _ (by positivity)⟩

/-- Any finite certified set of odd primes supplies a genuine upper constant.
The input is a finite product inequality, not an infinite Euler product axiom. -/
theorem oddDensity_le_mertens_product_of_finite_bound
    {T : Finset ℕ} {B : ℝ} {n : ℕ} {z : ℝ}
    (hn : 2 ≤ n) (hT : ∀ p ∈ T, p.Prime ∧ 2 < p ∧ p ≤ n)
    (hTprod : (∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ B)
    (hnz : (n : ℝ) < z) :
    oddDensity z ≤ 2 * B * primeProduct n := by
  classical
  let S := (primesUpTo n).erase 2
  have hS : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ n := by
    intro p hp
    obtain ⟨hne, hp⟩ := mem_erase.mp hp
    obtain ⟨hprime, hpn⟩ := mem_primesUpTo.mp hp
    exact ⟨hprime, by have := hprime.two_le; omega, hpn⟩
  have hSP : S ⊆ oddSievePrimes z := by
    intro p hp
    exact mem_oddSievePrimes.mpr ⟨(hS p hp).1, (hS p hp).2.1,
      (by exact_mod_cast (hS p hp).2.2 : (p : ℝ) ≤ n).trans_lt hnz⟩
  have h2 : 2 ∈ primesUpTo n := mem_primesUpTo.mpr ⟨Nat.prime_two, hn⟩
  have hprod := prod_erase_mul (primesUpTo n) (fun p : ℕ => 1 - 1 / (p : ℝ)) h2
  have hbase : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = 2 * primeProduct n := by
    change (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (1 - 1 / (2 : ℝ)) =
      primeProduct n at hprod
    linarith
  have hTS : T ⊆ S := by
    intro p hp
    exact mem_erase.mpr ⟨(by have := (hT p hp).2.1; omega),
      mem_primesUpTo.mpr ⟨(hT p hp).1, (hT p hp).2.2⟩⟩
  have htwin : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤ B :=
    (prod_le_prod_of_subset_of_le_one hTS
      (fun p _ => (twin_factor_bounds_sharp p).1)
      (fun p _ _ => (twin_factor_bounds_sharp p).2)).trans hTprod
  calc
    _ ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) :=
      prod_le_prod_of_subset_of_le_one hSP
        (fun p hp => (odd_factor_bounds_sharp (mem_oddSievePrimes.mp hp).2.1).1)
        (fun p hp _ => (odd_factor_bounds_sharp (mem_oddSievePrimes.mp hp).2.1).2)
    _ = (2 * primeProduct n) *
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [odd_linear_product_factorization S (fun p hp => (hS p hp).2.1), hbase]
    _ ≤ (2 * primeProduct n) * B :=
      mul_le_mul_of_nonneg_left htwin (mul_nonneg (by norm_num) (primeProduct_pos n).le)
    _ = _ := by ring

/-- Exactly the thirty-four odd primes at most 149. -/
def sharpOddPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149}

theorem sharpOddPrimes_conditions :
    ∀ p ∈ sharpOddPrimes, p.Prime ∧ 2 < p ∧ p ≤ 149 := by
  norm_num [sharpOddPrimes]

/-- A kernel-checked rational finite-product certificate. -/
theorem sharpOddPrimes_product_le :
    (∏ p ∈ sharpOddPrimes, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      (661 / 1000 : ℝ) := by
  norm_num [sharpOddPrimes]

theorem oddDensity_le_mertens_product_sharp {n : ℕ} {z : ℝ}
    (hn : 149 ≤ n) (hnz : (n : ℝ) < z) :
    oddDensity z ≤ 2 * (661 / 1000 : ℝ) * primeProduct n :=
  oddDensity_le_mertens_product_of_finite_bound (by omega)
    (fun p hp => ⟨(sharpOddPrimes_conditions p hp).1,
      (sharpOddPrimes_conditions p hp).2.1,
      (sharpOddPrimes_conditions p hp).2.2.trans hn⟩)
    sharpOddPrimes_product_le hnz

/-- Exact leading upper constant for the actual strict real sieve cutoff. -/
theorem eventually_oddDensity_log_upper_sharp {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop,
      oddDensity z * log z ≤
        2 * (661 / 1000 : ℝ) * exp (-Real.eulerMascheroniConstant) + δ := by
  have h := mertens_floor_half_log_tendsto.const_mul (2 * (661 / 1000 : ℝ))
  have he := h.eventually_lt_const (by linarith :
    2 * (661 / 1000 : ℝ) * exp (-Real.eulerMascheroniConstant) <
      2 * (661 / 1000 : ℝ) * exp (-Real.eulerMascheroniConstant) + δ)
  filter_upwards [he, eventually_ge_atTop (300 : ℝ)] with z hz hz300
  have hz0 : 0 < z := by linarith
  have hn : 149 ≤ ⌊z / 2⌋₊ := Nat.le_floor (by linarith)
  have hnz : (⌊z / 2⌋₊ : ℝ) < z :=
    (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans_lt (by linarith)
  have hh := mul_le_mul_of_nonneg_right (oddDensity_le_mertens_product_sharp hn hnz)
    (Real.log_nonneg (by linarith : 1 ≤ z))
  exact hh.trans (by simpa only [mul_assoc] using hz.le)


/-- Choose the F(2) perturbation before the scale so that the actual product
has the desired H2 box main coefficient. -/
theorem exists_odd_density_F2_main_sharp {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ Y : ℝ in atTop,
      oddDensity (Real.sqrt (Y ^ θ)) * (exp Real.eulerMascheroniConstant + τ) ≤
        (4 * (661 / 1000 : ℝ) / θ + δ) / log Y := by
  let A : ℝ := 2 * (661 / 1000 : ℝ) * exp (-Real.eulerMascheroniConstant)
  let f : ℝ → ℝ := fun t => (2 / θ) * (A + t) *
    (exp Real.eulerMascheroniConstant + t)
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hf0 : f 0 = 4 * (661 / 1000 : ℝ) / θ := by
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
  filter_upwards [ht.eventually (eventually_oddDensity_log_upper_sharp hτ),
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

#print axioms TwinH2.Iwaniec.sharpOddPrimes_product_le
#print axioms TwinH2.Iwaniec.eventually_oddDensity_log_upper_sharp
#print axioms TwinH2.Iwaniec.exists_odd_density_F2_main_sharp
