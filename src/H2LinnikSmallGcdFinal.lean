import H2LinnikShortPeriodAt
import H2LinnikNonzeroFinal

/-! At level 541/1000 the remaining signed nonzero-frequency target may
be restricted to gcd(r1,r2) below Y^(84/1000). The complementary operator
is bounded uniformly at both smooth scales. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion

namespace TwinH2.Linnik

theorem commonWeightedPairSum_partition (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (p : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g (fun _ _ _ => True) F =
      commonWeightedPairSum P D R S g p F +
      commonWeightedPairSum P D R S g (fun q r1 r2 => ¬ p q r1 r2) F := by
  unfold commonWeightedPairSum
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro r1 hr1
  apply sum_congr rfl
  intro r2 hr2
  by_cases h : p q r1 r2 <;> simp [h]

theorem pairSignedNonzero_partition (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (p : ℕ → ℕ → ℕ → Prop) (M : ℝ) :
    pairSignedNonzeroContribution P D R S g M =
      pairSignedNonzeroWhere P D R S g p M +
      pairSignedNonzeroWhere P D R S g (fun q r1 r2 => ¬ p q r1 r2) M := by
  unfold pairSignedNonzeroContribution pairSignedNonzeroWhere
  rw [commonWeightedPairSum_partition P D R S g p (nonzeroPairContribution M),
    commonWeightedPairSum_partition P D R S g p (nonzeroPairContribution (2*M))]
  simp only [Complex.add_re]
  ring

def HighSmallGcdSignedNonzero0541 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ a b c : ℝ, h2BoxAngles a b c →
      let θ := (541/1000:ℝ)
      let r := ipSmallExponent a
      let s := ipLargeExponentAt θ a
      let D := (TwinH2.boxModuli (Y^θ)).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
      ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^s) g →
        pairSignedNonzeroWhere (TwinH2.boxPrimes (Y^a)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ g
          (fun _ r1 r2 => (r1.gcd r2:ℝ) < Y^(84/1000:ℝ)) (Y^(b+c)) ≤
          C*Y^(1+a)/(log Y)^62

theorem highSignedNonzero_of_smallGcd_0541 (h : HighSmallGcdSignedNonzero0541) :
    HighSignedNonzeroEstimateAt (541/1000) := by
  obtain ⟨C,hC,hsmall⟩ := h
  obtain ⟨K,hK,hlarge⟩ := pairSignedNonzero_gcd_0541
  have hpay := power_gap_log_saving (ε := 1) (K := 1) (by norm_num) (by norm_num) 62
  refine ⟨C+K,add_nonneg hC hK,?_⟩
  filter_upwards [hsmall,hpay,eventually_ge_atTop (Real.exp 1)] with Y hs hp hY
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hlog : 1 ≤ log Y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hY
  intro a b c hang
  dsimp only
  intro g hg
  let D := (TwinH2.boxModuli (Y^(541/1000:ℝ))).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d)
  let p : ℕ → ℕ → ℕ → Prop := fun _ r1 r2 => (r1.gcd r2:ℝ) < Y^(84/1000:ℝ)
  have hD : ∀ d ∈ D, 0 < d := fun d hd => lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hd).2
  have hn : (fun q r1 r2 => ¬ p q r1 r2) =
      (fun (_ : ℕ) (r1 r2 : ℕ) => Y^(84/1000:ℝ) ≤ (r1.gcd r2:ℝ)) := by
    funext q r1 r2
    exact propext not_lt
  have hbig := (le_abs_self _).trans (hlarge Y hY1.le a b c hang D hD g hg)
  have hone : 1 ≤ Y^(1+a)/(log Y)^62 := by
    calc
      1 ≤ Y^a*log Y := one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow hY1.le (by linarith [hang.1])) hlog
      _ = 1*Y^(1+a-1)*log Y := by rw [show 1+a-1 = a by ring,one_mul]
      _ ≤ _ := hp a
  have hK' : K ≤ K*(Y^(1+a)/(log Y)^62) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hK
  rw [pairSignedNonzero_partition _ _ _ _ g p,hn]
  exact (add_le_add (hs a b c hang g hg) (hbig.trans hK')).trans_eq (by ring)

end TwinH2.Linnik

namespace TwinH2.BoxSum
open TwinH2.Linnik

theorem h2_of_small_gcd_signed_nonzero_0541 (h : HighSmallGcdSignedNonzero0541) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_high_signed_nonzero_0541 (highSignedNonzero_of_smallGcd_0541 h)

end TwinH2.BoxSum

#print axioms TwinH2.Linnik.pairSignedNonzero_partition
#print axioms TwinH2.Linnik.highSignedNonzero_of_smallGcd_0541
#print axioms TwinH2.BoxSum.h2_of_small_gcd_signed_nonzero_0541
