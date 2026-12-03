import H2LinnikCorrelation
import H2CommonModulus
import Mathlib.Data.Int.ModEq

/-!
# General CRT for the exact common-q centered correlation

The two Bezout/CRT proofs below are adapted from repository-root
MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryWZeroMode.lean,
subfish-zhou/goldbach-lean commit 9d4c3a4010d42aedd9e7231bf94386019cfffccc.
Original code is under Apache-2.0; the license is retained with this branch's
vendor/goldbach sources. No analytic estimate from that repository is assumed.

This module retains non-coprime moduli and all four principal-subtraction
terms. It does not estimate the resulting progression/Fourier sums.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik

/-- Cancellation uses a genuine Bezout inverse, including for integer operands. -/
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb

/-- General (not necessarily coprime-modulus) CRT constructs the multiplier
first; its Bezout inverse constructs an actual common product residue. -/
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))



/-- Exact compatibility for the product residue; the modulus gcd is retained. -/
def crtCompatible (d1 d2 n1 n2 : ℕ) : Prop :=
  n1.Coprime d1 ∧ n2.Coprime d2 ∧ Nat.ModEq (d1.gcd d2) n1 n2

def productCRTResidue (d1 d2 n1 n2 : ℕ) : ℤ :=
  if h : crtCompatible d1 d2 n1 n2 then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 (2 : ℤ))
  else 0

theorem productCRTResidue_spec {d1 d2 n1 n2 : ℕ}
    (hc : crtCompatible d1 d2 n1 n2) :
    ∀ m : ℤ, (Int.ModEq d1 (m*n1) 2 ∧ Int.ModEq d2 (m*n2) 2) ↔
      Int.ModEq (d1.lcm d2) m (productCRTResidue d1 d2 n1 n2) := by
  simpa only [productCRTResidue, dif_pos hc] using
    (Classical.choose_spec
      (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2 : ℤ))).2.2

theorem nat_product_modEq_iff (d m n : ℕ) :
    Nat.ModEq d (m*n) 2 ↔ Int.ModEq d ((m:ℤ)*n) 2 := by
  constructor
  · intro h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr h
  · intro h
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

theorem product_residues_compatible {d1 d2 m n1 n2 : ℕ}
    (hd1 : d1.Coprime 2) (hd2 : d2.Coprime 2)
    (h1 : Nat.ModEq d1 (m*n1) 2) (h2 : Nat.ModEq d2 (m*n2) 2) :
    crtCompatible d1 d2 n1 n2 := by
  obtain ⟨hm1,hn1⟩ := coprime_of_product_congruent_two hd1 h1
  obtain ⟨_,hn2⟩ := coprime_of_product_congruent_two hd2 h2
  have hm := hm1.of_dvd_right (Nat.gcd_dvd_left d1 d2)
  have hg1 := h1.of_dvd (Nat.gcd_dvd_left d1 d2)
  have hg2 := h2.of_dvd (Nat.gcd_dvd_right d1 d2)
  exact ⟨hn1,hn2,Nat.ModEq.cancel_left_of_coprime hm.symm (hg1.trans hg2.symm)⟩

def pairCount (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, if P m ∧ Q m then 1 else 0

/-- One actual CRT class, or exactly zero on incompatible data. -/
theorem residue_pairCount_eq_crt {d1 d2 n1 n2 : ℕ}
    (hd1 : d1.Coprime 2) (hd2 : d2.Coprime 2) (M : ℕ) :
    pairCount (fun m => Nat.ModEq d1 (m*n1) 2)
      (fun m => Nat.ModEq d2 (m*n2) 2) M =
      if crtCompatible d1 d2 n1 n2 then
        ∑ m ∈ Icc 1 M,
          if Int.ModEq (d1.lcm d2) (m:ℤ) (productCRTResidue d1 d2 n1 n2)
            then 1 else 0
      else 0 := by
  by_cases hc : crtCompatible d1 d2 n1 n2
  · rw [if_pos hc]
    apply sum_congr rfl
    intro m _
    have he := (and_congr (nat_product_modEq_iff d1 m n1)
      (nat_product_modEq_iff d2 m n2)).trans (productCRTResidue_spec hc (m:ℤ))
    simp only [he]
  · rw [if_neg hc]
    apply sum_eq_zero
    intro m _
    exact if_neg (fun h => hc (product_residues_compatible hd1 hd2 h.1 h.2))

/-- The entire centered correlation vanishes if either multiplier is a nonunit. -/
theorem centeredCorrelation_eq_zero_of_nonunit_left {d1 d2 n1 n2 M : ℕ}
    (hd1 : d1.Coprime 2) (hn1 : ¬ n1.Coprime d1) :
    centeredCorrelation d1 d2 n1 n2 M = 0 := by
  apply sum_eq_zero
  intro m _
  have hmn : ¬ (m*n1).Coprime d1 := fun h => hn1 (Nat.coprime_mul_iff_left.mp h).2
  rw [classDefect_eq_zero_of_not_coprime hd1 hmn, zero_mul]

private theorem centered_indicator_mul (P U Q V : Prop)
    [Decidable P] [Decidable U] [Decidable Q] [Decidable V] (x y : ℝ) :
    ((if P then (1:ℝ) else 0)-(if U then (1:ℝ) else 0)/x) *
      ((if Q then (1:ℝ) else 0)-(if V then (1:ℝ) else 0)/y) =
      (if P ∧ Q then 1 else 0) - (if P ∧ V then 1 else 0)/y -
        (if U ∧ Q then 1 else 0)/x + (if U ∧ V then 1 else 0)/(x*y) := by
  have hi (A B : Prop) [Decidable A] [Decidable B] :
      (if A then (1:ℝ) else 0)*(if B then (1:ℝ) else 0) =
        (if A ∧ B then 1 else 0) := by
    by_cases ha : A <;> by_cases hb : B <;> simp [ha,hb]
  rw [← hi P Q, ← hi P V, ← hi U Q, ← hi U V]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Exact four-count expansion. Both auxiliary coprimality filters remain. -/
theorem centeredCorrelation_eq_four_counts (d1 d2 n1 n2 M : ℕ) :
    centeredCorrelation d1 d2 n1 n2 M =
      pairCount (fun m => Nat.ModEq d1 (m*n1) 2)
        (fun m => Nat.ModEq d2 (m*n2) 2) M -
      pairCount (fun m => Nat.ModEq d1 (m*n1) 2)
        (fun m => (m*n2).Coprime d2) M / (Nat.totient d2 : ℝ) -
      pairCount (fun m => (m*n1).Coprime d1)
        (fun m => Nat.ModEq d2 (m*n2) 2) M / (Nat.totient d1 : ℝ) +
      pairCount (fun m => (m*n1).Coprime d1)
        (fun m => (m*n2).Coprime d2) M /
          ((Nat.totient d1 : ℝ)*(Nat.totient d2 : ℝ)) := by
  unfold centeredCorrelation pairCount
  rw [sum_div, sum_div, sum_div, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  unfold classDefect Nat.ModEq
  exact centered_indicator_mul
    (m*n1%d1 = 2%d1) ((m*n1).Coprime d1)
    (m*n2%d2 = 2%d2) ((m*n2).Coprime d2)
    (d1.totient:ℝ) (d2.totient:ℝ)

#print axioms residue_pairCount_eq_crt
#print axioms centeredCorrelation_eq_zero_of_nonunit_left
#print axioms centeredCorrelation_eq_four_counts
end TwinH2.Linnik
