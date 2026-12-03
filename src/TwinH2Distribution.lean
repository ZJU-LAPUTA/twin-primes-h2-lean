import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Centered congruence kernels for the fixed shift in Wu's dispersion estimate

The centering uses all invertible residue classes. The tensor estimates below
retain the sign before completing a modulus period.
-/

open Finset
open scoped BigOperators
open scoped Classical

namespace TwinH2.Dispersion

noncomputable section

variable {α β γ : Type*}

/-- The centered indicator of one point in a nonempty finite carrier. -/
def centered [DecidableEq α] (s : Finset α) (a x : α) : ℝ :=
  (if x = a then 1 else 0) - (if x ∈ s then 1 else 0) / (s.card : ℝ)

theorem sum_centered [Fintype α] [DecidableEq α] (s : Finset α) {a : α} (ha : a ∈ s) :
    ∑ x : α, centered s a x = 0 := by
  classical
  have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨a, ha⟩)
  simp [centered, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul, hs]

theorem sum_abs_centered_le [Fintype α] [DecidableEq α] (s : Finset α) {a : α} (ha : a ∈ s) :
    ∑ x : α, |centered s a x| ≤ 2 := by
  classical
  have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨a, ha⟩)
  calc
    _ ≤ ∑ x : α, ((if x = a then (1 : ℝ) else 0) +
          (if x ∈ s then 1 else 0) / (s.card : ℝ)) := by
      apply Finset.sum_le_sum
      intro x _
      dsimp only [centered]
      calc
        _ ≤ |(if x = a then (1 : ℝ) else 0)| +
              |(if x ∈ s then 1 else 0) / (s.card : ℝ)| := abs_sub _ _
        _ = _ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ = 2 := by
      simp [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, hs]
      <;> norm_num

private theorem against_centered [Fintype α] [DecidableEq α] (s : Finset α) (a : α) (f : α → ℝ) :
    ∑ x : α, f x * centered s a x = f a - (∑ x ∈ s, f x) / (s.card : ℝ) := by
  classical
  unfold centered
  simp only [mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul,
    mul_ite, mul_one, mul_zero]
  simp [← Finset.sum_filter]

/-- Two centered observations modulo the same modulus retain just the diagonal
and the reduced residue density. -/
theorem centered_covariance [Fintype α] [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∈ s) (b : α) :
    ∑ x : α, centered s a x * centered s b x = centered s a b := by
  have hsum : ∑ x ∈ s, centered s a x = 0 := by
    rw [← sum_centered s ha]
    apply Finset.sum_subset (subset_univ _)
    intro x _ hx
    have hxa : x ≠ a := fun he => hx (he.symm ▸ ha)
    simp [centered, hx, hxa]
  rw [against_centered, hsum, zero_div, sub_zero]

/-- Sum out one coordinate of a pair of independent reduced residues. -/
theorem centered_marginal [Fintype β] [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (a : α) {b : β} (hb : b ∈ t) (x : α) :
    ∑ y : β, centered (s.product t) (a,b) (x,y) = centered s a x := by
  classical
  have ht : (t.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr ⟨b, hb⟩
  by_cases ha : x = a
  · subst x
    by_cases hx : a ∈ s <;>
      simp [centered, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
        Finset.card_product, Prod.mk.injEq, hx, ht] <;> field_simp
  · by_cases hx : x ∈ s <;>
      simp [centered, Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.sum_mul,
        Finset.card_product, Prod.mk.injEq, ha, hx, ht] <;> field_simp

/-- The full-period correlation of moduli with a common CRT coordinate:
the common coordinate alone survives, including when the targets disagree. -/
theorem common_factor_covariance [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (t : Finset β) (u : Finset γ) {a a' : α} {b : β} {c : γ}
    (ha : a ∈ s) (hb : b ∈ t) (hc : c ∈ u) :
    (∑ x : α, ∑ y : β, ∑ z : γ,
      centered (s.product t) (a,b) (x,y) * centered (s.product u) (a',c) (x,z)) =
      centered s a a' := by
  simp_rw [← Finset.mul_sum, centered_marginal _ _ _ hc, ← Finset.sum_mul,
    centered_marginal _ _ _ hb]
  exact centered_covariance s ha a'

private theorem tensor_sum [Fintype α] [Fintype β] [Fintype γ] (e : γ ≃ α × β)
    (f : α → ℝ) (g : β → ℝ) :
    ∑ x : γ, f (e x).1 * g (e x).2 = (∑ x, f x) * ∑ y, g y := by
  classical
  calc
    _ = ∑ z : α × β, f z.1 * g z.2 := e.sum_comp (fun z => f z.1 * g z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]

/-- Complete zero frequency for independent centered residue classes. -/
theorem tensor_zero [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (e : γ ≃ α × β) (s : Finset α) (t : Finset β) {a : α} (ha : a ∈ s) (b : β) :
    ∑ x : γ, centered s a (e x).1 * centered t b (e x).2 = 0 := by
  rw [tensor_sum, sum_centered s ha, zero_mul]

/-- The unsigned mass of the discarded incomplete part costs at most four. -/
theorem tensor_abs_sum_le_four [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] (e : γ ≃ α × β) (s : Finset α) (t : Finset β) {a : α} {b : β}
    (ha : a ∈ s) (hb : b ∈ t) :
    ∑ x : γ, |centered s a (e x).1 * centered t b (e x).2| ≤ 4 := by
  simp_rw [abs_mul]
  rw [tensor_sum e (fun x => |centered s a x|) (fun y => |centered t b y|)]
  exact (mul_le_mul (sum_abs_centered_le s ha) (sum_abs_centered_le t hb)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The reduced residues as elements of the ring, with no multiplicities. -/
def reduced (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.map (⟨Units.val, Units.val_injective⟩ : (ZMod q)ˣ ↪ ZMod q)

@[simp] theorem mem_reduced {q : ℕ} [NeZero q] (x : ZMod q) :
    x ∈ reduced q ↔ IsUnit x := by
  classical
  simp [reduced, IsUnit]

@[simp] theorem card_reduced (q : ℕ) [NeZero q] : (reduced q).card = q.totient := by
  simp [reduced, ZMod.card_units_eq_totient]

/-- The actual centered congruence indicator at an invertible target. -/
def residueKernel (q : ℕ) [NeZero q] (r : (ZMod q)ˣ) (x : ZMod q) : ℝ :=
  centered (reduced q) (r : ZMod q) x

theorem residueKernel_eq (q : ℕ) [NeZero q] (r : (ZMod q)ˣ) (x : ZMod q) :
    residueKernel q r x = (if x = (r : ZMod q) then 1 else 0) -
     (if IsUnit x then 1 else 0) / (q.totient : ℝ) := by
  classical
  simp [residueKernel, centered]

/-- The complete two-modulus correlation vanishes for every coprime pair,
including the actual data-dependent residue classes in dispersion. -/
theorem coprime_correlation_zero {q d : ℕ} [NeZero q] [NeZero d] (hqd : q.Coprime d)
    (r : (ZMod q)ˣ) (s : (ZMod d)ˣ) :
    ∑ x : ZMod (q*d), residueKernel q r ((ZMod.chineseRemainder hqd x).1) *
        residueKernel d s ((ZMod.chineseRemainder hqd x).2) = 0 :=
  tensor_zero (ZMod.chineseRemainder hqd).toEquiv (reduced q) (reduced d)
    ((mem_reduced _).2 r.isUnit) (s : ZMod d)

theorem coprime_correlation_abs_le_four {q d : ℕ} [NeZero q] [NeZero d] (hqd : q.Coprime d)
    (r : (ZMod q)ˣ) (s : (ZMod d)ˣ) :
    ∑ x : ZMod (q*d), |residueKernel q r ((ZMod.chineseRemainder hqd x).1) *
        residueKernel d s ((ZMod.chineseRemainder hqd x).2)| ≤ 4 :=
  tensor_abs_sum_le_four (ZMod.chineseRemainder hqd).toEquiv (reduced q) (reduced d)
    ((mem_reduced _).2 r.isUnit) ((mem_reduced _).2 s.isUnit)

private theorem sum_range_modulus {q : ℕ} [NeZero q] (g : ZMod q → ℝ) :
    ∑ n ∈ range q, g (n : ZMod q) = ∑ x : ZMod q, g x := by
  classical
  apply Finset.sum_bij (fun (n : ℕ) _ => (n : ZMod q))
  · simp
  · intro n hn m hm h
    have H := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),
      ZMod.val_natCast_of_lt (mem_range.mp hm)] using H
  · intro x _
    exact ⟨x.val, mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · simp

private theorem sum_shifted_period {q : ℕ} [NeZero q] (g : ZMod q → ℝ) (start : ℕ) :
    ∑ n ∈ range q, g ((start+n : ℕ) : ZMod q) = ∑ x, g x := by
  calc
    _ = ∑ n ∈ range q, g ((start : ZMod q) + (n : ZMod q)) := by simp
    _ = ∑ y : ZMod q, g ((start : ZMod q) + y) :=
      sum_range_modulus (q := q) (fun y => g ((start : ZMod q) + y))
    _ = _ := Equiv.sum_comp (Equiv.addLeft (start : ZMod q)) g

/-- Complete periods vanish, and only the mass of one remaining period is paid. -/
theorem incomplete_of_zero_frequency {q : ℕ} [NeZero q] (g : ZMod q → ℝ)
    (hz : ∑ x, g x = 0) (start length : ℕ) :
    |∑ n ∈ range length, g ((start+n : ℕ) : ZMod q)| ≤ ∑ x, |g x| := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  induction length using Nat.strong_induction_on generalizing start with
  | h length ih =>
    by_cases hs : length ≤ q
    · calc
        _ ≤ ∑ n ∈ range length, |g ((start+n : ℕ) : ZMod q)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ range q, |g ((start+n : ℕ) : ZMod q)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hs) (fun _ _ _ => abs_nonneg _)
        _ = _ := sum_shifted_period (fun z => |g z|) start
    · have hl : length = q + (length - q) := by omega
      rw [hl, Finset.sum_range_add, sum_shifted_period g start, hz, zero_add]
      simpa only [Nat.add_assoc] using ih (length-q) (by omega) (start+q)

/-- For fixed residues the coprime-modulus cross term has an absolute, uniform
interval error. The length and the prime factors of both moduli can all vary. -/
theorem coprime_interval_correlation_le_four {q d : ℕ} [NeZero q] [NeZero d]
    (hqd : q.Coprime d) (r : (ZMod q)ˣ) (s : (ZMod d)ˣ) (start length : ℕ) :
    |∑ n ∈ range length, residueKernel q r ((start+n : ℕ) : ZMod q) *
       residueKernel d s ((start+n : ℕ) : ZMod d)| ≤ 4 := by
  let g : ZMod (q*d) → ℝ := fun x =>
    residueKernel q r ((ZMod.chineseRemainder hqd x).1) *
      residueKernel d s ((ZMod.chineseRemainder hqd x).2)
  have h := (incomplete_of_zero_frequency g (coprime_correlation_zero hqd r s) start length).trans
    (coprime_correlation_abs_le_four hqd r s)
  simpa only [g, map_natCast, Prod.fst_natCast, Prod.snd_natCast] using h

/-- Consequence of the two strong Fouvry inequalities before choosing the
modulus factor exponents. This obstruction applies to all such choices. -/
theorem fouvry_level_ceiling {ν r s ε : ℝ}
    (h₁ : 2*r+s ≤ 1-3*ε/2) (h₂ : 5*ν/4+7*r/4+2*s ≤ 1-3*ε/2) :
    r+s ≤ (5-5*ν)/9 - 5*ε/6 := by linarith

theorem fouvry_level_ceiling_on_h2 {ν r s ε : ℝ} (hν : 1/10 ≤ ν)
    (h₁ : 2*r+s ≤ 1-3*ε/2) (h₂ : 5*ν/4+7*r/4+2*s ≤ 1-3*ε/2) :
    r+s ≤ 1/2 - 5*ε/6 := by
  linarith [fouvry_level_ceiling h₁ h₂]

/-- Unrestricted modulus factor sizes for this fixed instance of
Iwaniec--Pomykała's proposition. The smaller modulus is paired with the
short prime variable. -/
def ipSmallExponent (ν : ℝ) : ℝ := ν - 1/1000

def ipLargeExponent (ν : ℝ) : ℝ := 73/128 - ipSmallExponent ν

/-- The two portions of Wu's Lemma 2.5 give the specified fixed level even
on a fixed open neighborhood of the angular domain. -/
theorem wu_small_prime_fixed_margin {ν : ℝ} (hlo : 9/100 ≤ ν) (hhi : ν ≤ 21/100) :
    73/128 + 7/3200 ≤ if ν ≤ 1/10 then 1/2 + ν else (5-2*ν)/8 := by
  split <;> linarith

/-- In the dyadic Iwaniec--Pomykała form the three conditions are
Q₁ X^ε < N, Q₁ Q₂² < N X^(1-ε), Q₁⁴ Q₂⁸ N⁶ < X^(5-ε).
One split and ε = 1/2000 work throughout the angular neighborhood.
The inequalities continue to hold on dyadic subblocks of either modulus. -/
theorem ip_h2_parameter_split {ν : ℝ} (hlo : 9/100 ≤ ν) (hhi : ν ≤ 21/100) :
    0 < ipSmallExponent ν ∧ 0 < ipLargeExponent ν ∧
    ipSmallExponent ν + ipLargeExponent ν = 73/128 ∧
    ∀ u v : ℝ, u ≤ ipSmallExponent ν → v ≤ ipLargeExponent ν →
      u + 1/2000 < ν ∧ u + 2*v < 1 + ν - 1/2000 ∧
      4*u + 8*v + 6*ν < 5 - 1/2000 := by
  unfold ipLargeExponent ipSmallExponent
  refine ⟨by linarith, by linarith, by ring, ?_⟩
  intro u v hu hv
  refine ⟨by linarith, by linarith, by linarith⟩

end
end TwinH2.Dispersion
