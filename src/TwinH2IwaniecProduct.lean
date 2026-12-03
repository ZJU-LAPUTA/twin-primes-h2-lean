import TwinH2LinearSieve
import AnalyticNumberTheory.Mertens.Theorems
import Mathlib.Topology.Order.LeftRight

/-! The true odd inverse-totient Euler product has the required upper main
constant. The five-prime certificate is applied to finite products; the only
analytic input used here is the proved Mertens theorem with exp(-gamma).
Strict real cutoffs are handled by a smaller integer cutoff floor(z/2). -/

open Filter Finset Real
open scoped BigOperators Topology

namespace TwinH2.Iwaniec

open AnalyticNumberTheory.Mertens

noncomputable def oddDensity (z : ℝ) : ℝ :=
  ∏ p ∈ oddSievePrimes z, (1 - 1 / ((p : ℝ) - 1))

private theorem odd_factor_bounds {p : ℕ} (hp : 2 < p) :
    0 ≤ 1 - 1 / ((p : ℝ) - 1) ∧ 1 - 1 / ((p : ℝ) - 1) ≤ 1 := by
  have hpR : (2 : ℝ) < p := by exact_mod_cast hp
  have hd : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)),
    sub_le_self _ (div_nonneg (by norm_num) hd.le)⟩

private theorem twin_factor_bounds (p : ℕ) :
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

theorem oddDensity_nonneg (z : ℝ) : 0 ≤ oddDensity z :=
  prod_nonneg (fun p hp => (odd_factor_bounds (mem_oddSievePrimes.mp hp).2.1).1)

/-- A finite, exact comparison; all primes at most n are strictly below z. -/
theorem oddDensity_le_mertens_product {n : ℕ} {z : ℝ}
    (hn : 13 ≤ n) (hnz : (n : ℝ) < z) :
    oddDensity z ≤ 2 * (11011 / 16384 : ℝ) * primeProduct n := by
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
  have h2 : 2 ∈ primesUpTo n :=
    mem_primesUpTo.mpr ⟨Nat.prime_two, by omega⟩
  have hprod := prod_erase_mul (primesUpTo n) (fun p : ℕ => 1 - 1 / (p : ℝ)) h2
  have hbase : (∏ p ∈ S, (1 - 1 / (p : ℝ))) = 2 * primeProduct n := by
    change (∏ p ∈ S, (1 - 1 / (p : ℝ))) * (1 - 1 / (2 : ℝ)) =
      primeProduct n at hprod
    linarith
  let T : Finset ℕ := {3, 5, 7, 11, 13}
  have hTS : T ⊆ S := by
    intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [S, mem_primesUpTo] <;> omega
  have htwin : (∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
      (11011 / 16384 : ℝ) := by
    calc
      _ ≤ ∏ p ∈ T, (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
        prod_le_prod_of_subset_of_le_one hTS
          (fun p _ => (twin_factor_bounds p).1)
          (fun p _ _ => (twin_factor_bounds p).2)
      _ = _ := by norm_num [T]
  calc
    _ ≤ ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) :=
      prod_le_prod_of_subset_of_le_one hSP
        (fun p hp => (odd_factor_bounds (mem_oddSievePrimes.mp hp).2.1).1)
        (fun p hp _ => (odd_factor_bounds (mem_oddSievePrimes.mp hp).2.1).2)
    _ = (2 * primeProduct n) *
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [odd_linear_product_factorization S (fun p hp => (hS p hp).2.1), hbase]
    _ ≤ (2 * primeProduct n) * (11011 / 16384 : ℝ) :=
      mul_le_mul_of_nonneg_left htwin (mul_nonneg (by norm_num) (primeProduct_pos n).le)
    _ = _ := by ring

theorem mertens_product_log_tendsto :
    Tendsto (fun n : ℕ => primeProduct n * log (n : ℝ)) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  obtain ⟨C, hC, hbound⟩ := primeProduct_mertens_nat
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ =>
      primeProduct n * log (n : ℝ) - exp (-Real.eulerMascheroniConstant))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hlog : Tendsto
      (fun n : ℕ => C / log (n : ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hL : 0 < log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Real.norm_eq_abs]
    calc
      _ = |primeProduct n - exp (-Real.eulerMascheroniConstant) / log (n : ℝ)| *
          log (n : ℝ) := by
        rw [show primeProduct n * log (n : ℝ) - exp (-Real.eulerMascheroniConstant) =
          (primeProduct n - exp (-Real.eulerMascheroniConstant) / log (n : ℝ)) *
            log (n : ℝ) by field_simp]
        rw [abs_mul, abs_of_pos hL]
      _ ≤ C / log (n : ℝ) ^ 2 * log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (hbound n hn) hL.le
      _ = C / log (n : ℝ) := by field_simp
  simpa only [sub_add_cancel, zero_add] using
    herr.add_const (exp (-Real.eulerMascheroniConstant))

theorem tendsto_log_floor_half_div_log :
    Tendsto (fun z : ℝ => log (⌊z / 2⌋₊ : ℝ) / log z) atTop (𝓝 1) := by
  have hlower : Tendsto (fun z : ℝ => 1 - log 4 / log z) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop : Tendsto
        (fun z : ℝ => log 4 / log z) atTop (𝓝 0)))
  have hb : ∀ᶠ z : ℝ in atTop,
      1 - log 4 / log z ≤ log (⌊z / 2⌋₊ : ℝ) / log z ∧
        log (⌊z / 2⌋₊ : ℝ) / log z ≤ 1 := by
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    have hL : 0 < log z := Real.log_pos (by linarith)
    have hnlo : z / 4 ≤ (⌊z / 2⌋₊ : ℝ) := by
      have hh := Nat.sub_one_lt_floor (z / 2)
      linarith
    have hn0 : 0 < (⌊z / 2⌋₊ : ℝ) :=
      (by positivity : 0 < z / 4).trans_le hnlo
    have hnhi : (⌊z / 2⌋₊ : ℝ) ≤ z :=
      (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans (by linarith)
    have hlo := Real.log_le_log (by positivity : 0 < z / 4) hnlo
    rw [Real.log_div hz0.ne' (by norm_num)] at hlo
    have hhi := Real.log_le_log hn0 hnhi
    constructor
    · apply (le_div_iff₀ hL).mpr
      calc
        _ = log z - log 4 := by field_simp
        _ ≤ _ := hlo
    · exact (div_le_one hL).mpr hhi
  exact hlower.squeeze' tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem mertens_floor_half_log_tendsto :
    Tendsto (fun z : ℝ => primeProduct ⌊z / 2⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hhalf : Tendsto (fun z : ℝ => z / 2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hfloor : Tendsto (fun z : ℝ => ⌊z / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hhalf
  have hratio : Tendsto (fun z : ℝ => log z / log (⌊z / 2⌋₊ : ℝ))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      tendsto_log_floor_half_div_log.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h := (mertens_product_log_tendsto.comp hfloor).mul hratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hfloor.eventually_ge_atTop 2] with z hz
  have hlog : log (⌊z / 2⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊z / 2⌋₊ by omega))).ne'
  dsimp only [Function.comp_def]
  field_simp

/-- Exact leading upper constant for the actual strict real sieve cutoff. -/
theorem eventually_oddDensity_log_upper {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop,
      oddDensity z * log z ≤
        2 * (11011 / 16384 : ℝ) * exp (-Real.eulerMascheroniConstant) + δ := by
  have h := mertens_floor_half_log_tendsto.const_mul (2 * (11011 / 16384 : ℝ))
  have he := h.eventually_lt_const (by linarith :
    2 * (11011 / 16384 : ℝ) * exp (-Real.eulerMascheroniConstant) <
      2 * (11011 / 16384 : ℝ) * exp (-Real.eulerMascheroniConstant) + δ)
  filter_upwards [he, eventually_ge_atTop (28 : ℝ)] with z hz hz28
  have hz0 : 0 < z := by linarith
  have hn : 13 ≤ ⌊z / 2⌋₊ := Nat.le_floor (by linarith)
  have hnz : (⌊z / 2⌋₊ : ℝ) < z :=
    (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans_lt (by linarith)
  have hh := mul_le_mul_of_nonneg_right (oddDensity_le_mertens_product hn hnz)
    (Real.log_nonneg (by linarith : 1 ≤ z))
  exact hh.trans (by simpa only [mul_assoc] using hz.le)


/-- Choose the F(2) perturbation before the scale so that the actual product
has the desired H2 box main coefficient. -/
theorem exists_odd_density_F2_main {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ Y : ℝ in atTop,
      oddDensity (Real.sqrt (Y ^ θ)) * (exp Real.eulerMascheroniConstant + τ) ≤
        (4 * (11011 / 16384 : ℝ) / θ + δ) / log Y := by
  let A : ℝ := 2 * (11011 / 16384 : ℝ) * exp (-Real.eulerMascheroniConstant)
  let f : ℝ → ℝ := fun t => (2 / θ) * (A + t) *
    (exp Real.eulerMascheroniConstant + t)
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hf0 : f 0 = 4 * (11011 / 16384 : ℝ) / θ := by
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
  filter_upwards [ht.eventually (eventually_oddDensity_log_upper hτ),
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

#print axioms TwinH2.Iwaniec.eventually_oddDensity_log_upper
#print axioms TwinH2.Iwaniec.exists_odd_density_F2_main
