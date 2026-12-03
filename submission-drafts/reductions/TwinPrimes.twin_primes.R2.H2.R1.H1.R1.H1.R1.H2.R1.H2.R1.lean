import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Separate the ordinary Mertens product from the finite odd-prime correction. -/
-- Credit: @ZJU-LAPUTA
open Real Finset Filter
open scoped Topology BigOperators Classical
namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- Mertens' classical third theorem on the natural-number cutoffs. -/
def H1 : Prop :=
  let product (n : ℕ) := ∏ p ∈ (Ioc 0 n).filter Nat.Prime, (1 - 1 / (p : ℝ))
  Tendsto (fun n : ℕ => product n * log (n : ℝ)) atTop (𝓝 (exp (-eulerMascheroniConstant)))

/-- Finite comparison using the rational correction certified up to 641. -/
def H2 : Prop :=
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let V (z : ℝ) := ∏ p ∈ ps z, (1 - 1 / ((p : ℝ) - 1))
  let product (n : ℕ) := ∏ p ∈ (Ioc 0 n).filter Nat.Prime, (1 - 1 / (p : ℝ))
  ∀ (n : ℕ) (z : ℝ), 641 ≤ n → (n : ℝ) < z → V z ≤ 2 * (6603/10000 : ℝ) * product n

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hM hC
  let primeProduct (n : ℕ) := ∏ p ∈ (Ioc 0 n).filter Nat.Prime, (1 - 1 / (p : ℝ))
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let oddDensity (z : ℝ) := ∏ p ∈ ps z, (1 - 1 / ((p : ℝ) - 1))
  have mertens_product_log_tendsto : Tendsto (fun n : ℕ => primeProduct n * log (n : ℝ)) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := hM
  have oddDensity_le_mertens_product_tighter {n : ℕ} {z : ℝ} (hn : 641 ≤ n) (hnz : (n : ℝ) < z) :
      oddDensity z ≤ 2 * (6603 / 10000 : ℝ) * primeProduct n := hC n z hn hnz
  have tendsto_log_floor_half_div_log :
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
  have mertens_floor_half_log_tendsto :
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
  have eventually_oddDensity_log_upper_tighter {δ : ℝ} (hδ : 0 < δ) :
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
  have exists_odd_density_F2_main_tighter {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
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
  exact exists_odd_density_F2_main_tighter (θ:=541/1000) (δ:=1/10000) (by norm_num) (by norm_num)

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
