import TwinH2Shells
import TwinH2Distribution

open Finset Filter Real
open scoped BigOperators

namespace TwinH2.Dispersion

noncomputable section

def factorRange (R : ℝ) : Finset ℕ := Icc 1 ⌊R⌋₊

def rectangle (R S : ℝ) : Finset (ℕ × ℕ) :=
  (factorRange R).product (factorRange S)

private theorem factor_fibre {R S : ℝ} {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) {d : ℕ} (hd : d ≠ 0) :
    (∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 = d), f t.1*g t.2) = (f*g) d := by
  classical
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_subset
  · intro t ht
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ht).2, hd⟩
  · rintro ⟨u,v⟩ ht hnot
    have huv : u*v = d := (Nat.mem_divisorsAntidiagonal.mp ht).1
    have hu : 1 ≤ u := by
      by_contra! h
      have : u = 0 := by omega
      simp [this, hd.symm] at huv
    have hv : 1 ≤ v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this, hd.symm] at huv
    by_cases hR : R < (u : ℝ)
    · simp [hf.1 u hR]
    by_cases hS : S < (v : ℝ)
    · simp [hg.1 v hS]
    exact (hnot (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hu, Nat.le_floor (le_of_not_gt hR)⟩,
       mem_Icc.mpr ⟨hv, Nat.le_floor (le_of_not_gt hS)⟩⟩, huv⟩)).elim

/-- Exact expansion on a rectangular pair of modulus supports. The signs, repeated
factorizations and the odd-modulus condition of Wu's remainder are retained. -/
theorem convolution_rectangle (Q R S : ℝ) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) (error : ℕ → ℂ) :
    ∑ d ∈ boxModuli Q, (f*g) d * error d =
      ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
        (f t.1 * g t.2) * error (t.1*t.2) := by
  classical
  calc
    _ = ∑ d ∈ boxModuli Q, ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 = d),
        (f t.1*g t.2) * error (t.1*t.2) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [← factor_fibre hf hg hd0, Finset.sum_mul]
      apply sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ = _ := Finset.sum_fiberwise_eq_sum_filter _ _ _ _

/-- A fixed neighborhood of the ordered angular domain. Only the first variable
is used as the short prime. -/
def h2BoxAngles (a b c : ℝ) : Prop :=
  9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c = 1

/-- Remaining analytic input for the direct Iwaniec--Pomykała specialization,
after both modulus sums have been assembled from dyadic rectangles. -/
def FixedSplitBoxEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let Q := Y^(73/128 : ℝ)
    let R := Y^(ipSmallExponent a)
    let S := Y^(ipLargeExponent a)
    ∀ f g : ArithmeticFunction ℂ, OrderOneAt R f → OrderOneAt S g →
      ‖∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
        (f t.1*g t.2) * primeBoxDiscrepancy Y a b c (t.1*t.2)‖ ≤ C*Y/(log Y)^30

/-- A properly signed angular specialization; each weight is factored once at
the split certified by the three Iwaniec--Pomykała inequalities. -/
theorem angular_box_bound_of_fixed_split (h : FixedSplitBoxEstimate) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      ∀ w : ArithmeticFunction ℂ, WellFactorableOne (Y^(73/128 : ℝ)) w →
        ‖∑ d ∈ boxModuli (Y^(73/128 : ℝ)), w d * primeBoxDiscrepancy Y a b c d‖ ≤
          C*Y/(log Y)^30 := by
  obtain ⟨C,hC,hbox⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hbox, eventually_ge_atTop (1:ℝ)] with Y hYbox hY
  intro a b c hang w hw
  obtain ⟨ha,hb,hsum,_⟩ := ip_h2_parameter_split hang.1 hang.2.1
  have hsplit : Y^(73/128 : ℝ) = Y^(ipSmallExponent a)*Y^(ipLargeExponent a) := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY), hsum]
  obtain ⟨f,g,hf,hg,rfl⟩ := hw.2 _ _ (Real.one_le_rpow hY ha.le)
    (Real.one_le_rpow hY hb.le) hsplit
  rw [convolution_rectangle _ _ _ hf hg]
  exact hYbox a b c hang f g hf hg

end
end TwinH2.Dispersion
