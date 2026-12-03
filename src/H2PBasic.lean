import H2PTotient
import BombieriVinogradov.Proof.PrimeCountingConversion.PrimeCountBridge
import BombieriVinogradov.Definitions.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Elementary endpoint estimates for the large-modulus part of prime SW. -/

open Filter Finset
open BombieriVinogradov.PrimeCountingConversion

namespace TwinH2.PrimeConditions

theorem primeProgressionNat_le_div_add_one (N q : ℕ) (a : ZMod q) :
    primeProgressionNat N q a ≤ N / q + 1 := by
  classical
  let S := (Icc 1 N).filter (fun n : ℕ => n.Prime ∧ (n : ZMod q) = a)
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro m hm n hn he
    have hcast : (m : ZMod q) = n :=
      (mem_filter.mp hm).2.2.trans (mem_filter.mp hn).2.2.symm
    have hmod : m % q = n % q := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
    change m / q = n / q at he
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
      _ = n % q + q * (n / q) := by rw [hmod, he]
      _ = n := Nat.mod_add_div n q
  have himage : S.image (fun n => n / q) ⊆ range (N / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
  calc
    primeProgressionNat N q a = S.card := rfl
    _ = (S.image (fun n => n / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (N / q + 1)).card := card_le_card himage
    _ = _ := card_range _

theorem primeGlobalNat_le (N : ℕ) : primeGlobalNat N ≤ N := by
  unfold primeGlobalNat
  calc
    _ ≤ (Icc 1 N).card := card_filter_le _ _
    _ = N := by simp

theorem primeCounting_le {x : ℝ} (hx : 0 ≤ x) :
    BombieriVinogradov.primeCounting x ≤ x := by
  change (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x
  rw [← primeGlobalNat_eq_primeCounting]
  exact (Nat.cast_le.mpr (primeGlobalNat_le _)).trans (Nat.floor_le hx)

theorem primeCountingZMod_le {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (a : ZMod q) :
    (Real.primeCountingZMod x q a : ℝ) ≤ x / q + 1 := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  have hn := Nat.mul_le_mul_left q (primeProgressionNat_le_div_add_one ⌊x⌋₊ q a)
  have hd := Nat.mul_div_le ⌊x⌋₊ q
  have hb : q * primeProgressionNat ⌊x⌋₊ q a ≤ ⌊x⌋₊ + q := by
    nlinarith
  have hcast : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤ x + q :=
    (by exact_mod_cast hb : (q : ℝ) * primeProgressionNat ⌊x⌋₊ q a ≤
      (⌊x⌋₊ : ℝ) + q).trans (add_le_add (Nat.floor_le hx) le_rfl)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hh : (primeProgressionNat ⌊x⌋₊ q a : ℝ) ≤ (x + (q : ℝ)) / q :=
    (le_div_iff₀ hqR).2 (by simpa [mul_comm] using hcast)
  calc
    _ ≤ (x + q) / q := hh
    _ = x / q + 1 := by field_simp

theorem prime_endpoint_trivial {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q)
    (a : (ZMod q)ˣ) :
    BombieriVinogradov.primeDiscrepancy x q a ≤
      x / q + 1 + 2 * x / Real.sqrt q := by
  have hφ := reciprocal_totient_le_two_div_sqrt hq
  have hcount := primeCounting_le hx
  have hprog := primeCountingZMod_le hx hq (a : ZMod q)
  have hmain : 0 ≤ BombieriVinogradov.primeCounting x / (q.totient : ℝ) := by
    change 0 ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) / (q.totient : ℝ)
    positivity
  unfold BombieriVinogradov.primeDiscrepancy
  calc
    _ ≤ |(Real.primeCountingZMod x q (a : ZMod q) : ℝ)| +
        |BombieriVinogradov.primeCounting x / (q.totient : ℝ)| := abs_sub _ _
    _ = (Real.primeCountingZMod x q (a : ZMod q) : ℝ) +
        BombieriVinogradov.primeCounting x / (q.totient : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hmain]
    _ ≤ (x / q + 1) + x / (q.totient : ℝ) := by
      exact add_le_add hprog (div_le_div_of_nonneg_right hcount (Nat.cast_nonneg _))
    _ ≤ (x / q + 1) + 2 * x / Real.sqrt q := by
      apply add_le_add le_rfl
      calc
        x / (q.totient : ℝ) = x * (1 / (q.totient : ℝ)) := by ring
        _ ≤ x * (2 / Real.sqrt q) := mul_le_mul_of_nonneg_left hφ hx
        _ = _ := by ring

theorem large_modulus_scalar {x : ℝ} (hx : 1 ≤ x) {q : ℕ}
    (hq : 0 < q) (hlarge : x ^ (1/3 : ℝ) ≤ (q : ℝ)) :
    x / q + 1 + 2*x / Real.sqrt q ≤ 4 * x ^ (5/6 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpow : 0 < x ^ (1/6 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hsix : x ^ (1/6 : ℝ) ≤ x ^ (1/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hsqrt : x ^ (1/6 : ℝ) ≤ Real.sqrt q := by
    calc
      _ = Real.sqrt (x ^ (1/3 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hlarge
  have hdiv : x / x ^ (1/6 : ℝ) = x ^ (5/6 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) / x ^ (1/6 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) - 1/6) := (Real.rpow_sub hx0 _ _).symm
      _ = _ := by norm_num
  have hqbound : x / q ≤ x ^ (5/6 : ℝ) := by
    rw [← hdiv]
    exact div_le_div_of_nonneg_left hx0.le hpow (hsix.trans hlarge)
  have hsbound : 2 * x / Real.sqrt q ≤ 2 * x ^ (5/6 : ℝ) := by
    calc
      _ ≤ 2 * x / x ^ (1/6 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpow hsqrt
      _ = _ := by rw [mul_div_assoc, hdiv]
  have hone : 1 ≤ x ^ (5/6 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith

theorem prime_endpoint_large_modulus {x : ℝ} (hx : 1 ≤ x) {q : ℕ}
    (hq : 0 < q) (hlarge : x ^ (1/3 : ℝ) ≤ (q : ℝ)) (a : (ZMod q)ˣ) :
    BombieriVinogradov.primeDiscrepancy x q a ≤ 4 * x ^ (5/6 : ℝ) :=
  (prime_endpoint_trivial (by linarith) hq a).trans (large_modulus_scalar hx hq hlarge)

/-- Any fixed logarithmic loss is eventually absorbed by the power saving. -/
theorem log_rpow_le_rpow_eventually (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ A ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop A hδ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hb hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx) A),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) δ), one_mul] using hb

#print axioms prime_endpoint_large_modulus
#print axioms log_rpow_le_rpow_eventually

end TwinH2.PrimeConditions
