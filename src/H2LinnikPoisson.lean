import H2LinnikCRT
import H2LinnikSmooth
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWZeroMode

/-!
# Exact common-q smooth dispersion and the actual CRT Fourier phase

The same q occurs in d1=q*r1 and d2=q*r2. Arbitrary complex g is kept with
its conjugate, both carrier masks are present, and the three principal
subtraction terms are retained literally. Only the RR count is replaced by
its proved CRT Poisson expansion in this module. Zero-mode cancellation,
frequency truncation, and a signed off-diagonal bound remain to be proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

def weightedPairCount (T : Finset ℕ) (w : ℕ → ℝ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] : ℝ :=
  ∑ m ∈ T, if P m ∧ Q m then w m else 0

def weightedCenteredCorrelation (T : Finset ℕ) (w : ℕ → ℝ)
    (d1 d2 n1 n2 : ℕ) : ℝ :=
  ∑ m ∈ T, w m * classDefect d1 2 (m*n1) * classDefect d2 2 (m*n2)

private theorem weighted_centered_indicator (P U Q V : Prop)
    [Decidable P] [Decidable U] [Decidable Q] [Decidable V] (x y w : ℝ) :
    w*((if P then (1:ℝ) else 0)-(if U then (1:ℝ) else 0)/x)*
      ((if Q then (1:ℝ) else 0)-(if V then (1:ℝ) else 0)/y) =
      (if P ∧ Q then w else 0) - (if P ∧ V then w else 0)/y -
        (if U ∧ Q then w else 0)/x + (if U ∧ V then w else 0)/(x*y) := by
  by_cases hP : P <;> by_cases hU : U <;> by_cases hQ : Q <;> by_cases hV : V <;>
    simp only [hP,hU,hQ,hV,if_true,if_false,and_self,and_true,and_false,false_and,true_and]
    <;> ring

theorem weightedCenteredCorrelation_eq_four_counts (T : Finset ℕ) (w : ℕ → ℝ)
    (d1 d2 n1 n2 : ℕ) :
    weightedCenteredCorrelation T w d1 d2 n1 n2 =
      weightedPairCount T w (fun m => Nat.ModEq d1 (m*n1) 2)
        (fun m => Nat.ModEq d2 (m*n2) 2) -
      weightedPairCount T w (fun m => Nat.ModEq d1 (m*n1) 2)
        (fun m => (m*n2).Coprime d2) / (d2.totient:ℝ) -
      weightedPairCount T w (fun m => (m*n1).Coprime d1)
        (fun m => Nat.ModEq d2 (m*n2) 2) / (d1.totient:ℝ) +
      weightedPairCount T w (fun m => (m*n1).Coprime d1)
        (fun m => (m*n2).Coprime d2) / ((d1.totient:ℝ)*(d2.totient:ℝ)) := by
  unfold weightedCenteredCorrelation weightedPairCount
  rw [sum_div,sum_div,sum_div,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  unfold classDefect Nat.ModEq
  exact weighted_centered_indicator
    (m*n1%d1=2%d1) ((m*n1).Coprime d1)
    (m*n2%d2=2%d2) ((m*n2).Coprime d2)
    (d1.totient:ℝ) (d2.totient:ℝ) (w m)

theorem weighted_atom_correlation_sum (T D : Finset ℕ) (w : ℕ → ℝ)
    (g : ℕ → ℂ) (q : ℕ) (t1 t2 : ℕ×ℕ) :
    (∑ m ∈ T, (w m:ℂ)*blockAtom D g q m t1*conj (blockAtom D g q m t2)) =
      if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
        (g t1.2*conj (g t2.2))*
          (weightedCenteredCorrelation T w (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
      else 0 := by
  by_cases h1 : q*t1.2 ∈ D <;> by_cases h2 : q*t2.2 ∈ D
  · simp only [blockAtom,h1,h2,if_true,and_self,map_mul,Complex.conj_ofReal,
      weightedCenteredCorrelation,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum]
    apply sum_congr rfl
    intro m hm
    ring
  · simp [blockAtom,h1,h2]
  · simp [blockAtom,h1,h2]
  · simp [blockAtom,h1,h2]

theorem weighted_block_square_eq_correlations (T P D : Finset ℕ) (w : ℕ → ℝ)
    (S : ℝ) (g : ℕ → ℂ) (q : ℕ) :
    ((∑ m ∈ T, w m*‖blockKernel P D S g q m‖^2:ℝ):ℂ) =
      ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
        if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
          (g t1.2*conj (g t2.2))*
            (weightedCenteredCorrelation T w (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
        else 0 := by
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul,blockKernel_eq_sum_atoms,norm_sum_sq_cast,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro t1 ht1
  rw [sum_comm]
  apply sum_congr rfl
  intro t2 ht2
  simpa only [mul_assoc] using weighted_atom_correlation_sum T D w g q t1 t2

theorem smoothWeightedBlockEnergy_eq_correlations (P D : Finset ℕ)
    (R S : ℝ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D R S g M =
      (∑ q ∈ factorRange R,
        ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
          if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
            (q:ℂ)*(g t1.2*conj (g t2.2))*
              (weightedCenteredCorrelation (dyadicCutoffNatSupport M)
                (fun m => scaledDyadicCutoff M m) (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
          else 0).re := by
  have he : (smoothWeightedBlockEnergy P D R S g M:ℂ) =
      ∑ q ∈ factorRange R,
        ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
          if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
            (q:ℂ)*(g t1.2*conj (g t2.2))*
              (weightedCenteredCorrelation (dyadicCutoffNatSupport M)
                (fun m => scaledDyadicCutoff M m) (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
          else 0 := by
    unfold smoothWeightedBlockEnergy
    rw [Complex.ofReal_sum]
    apply sum_congr rfl
    intro q hq
    rw [Complex.ofReal_mul,weighted_block_square_eq_correlations]
    simp only [mul_sum,Complex.ofReal_natCast]
    apply sum_congr rfl
    intro t1 ht1
    apply sum_congr rfl
    intro t2 ht2
    split_ifs <;> ring
  simpa only [Complex.ofReal_re] using congrArg Complex.re he

def crtZeroFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if crtCompatible d1 d2 n1 n2 then (M/(d1.lcm d2))*dyadicCutoffMass else 0

def crtNonzeroFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) (h : ℤ) : ℂ :=
  if crtCompatible d1 d2 n1 n2 then
    dyadicCutoffPoissonRemainder (M/(d1.lcm d2))
      ((TwinH2.Linnik.productCRTResidue d1 d2 n1 n2:ℝ)/(d1.lcm d2)) h
  else 0

@[simp] theorem crtNonzeroFrequency_zero (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    crtNonzeroFrequency M d1 d2 n1 n2 0 = 0 := by
  simp [crtNonzeroFrequency,dyadicCutoffPoissonRemainder]

theorem weighted_residue_pair_eq_poisson {M : ℝ} (hM : 0 < M)
    {d1 d2 n1 n2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (ho1 : d1.Coprime 2) (ho2 : d2.Coprime 2) :
    weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => Nat.ModEq d2 (m*n2) 2) =
      crtZeroFrequency M d1 d2 n1 n2 +
        (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re := by
  by_cases hc : crtCompatible d1 d2 n1 n2
  · simp only [crtZeroFrequency,crtNonzeroFrequency,if_pos hc]
    have he : weightedPairCount (dyadicCutoffNatSupport M)
        (fun m => scaledDyadicCutoff M m)
        (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => Nat.ModEq d2 (m*n2) 2) =
        ∑ m ∈ dyadicCutoffNatSupport M,
          if Int.ModEq (d1.lcm d2) (m:ℤ) (TwinH2.Linnik.productCRTResidue d1 d2 n1 n2)
            then scaledDyadicCutoff M m else 0 := by
      apply sum_congr rfl
      intro m hm
      have hi := (and_congr (nat_product_modEq_iff d1 m n1)
        (nat_product_modEq_iff d2 m n2)).trans (TwinH2.Linnik.productCRTResidue_spec hc (m:ℤ))
      simp only [hi]
    rw [he]
    exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne')) _
  · simp only [crtZeroFrequency,crtNonzeroFrequency,if_neg hc,tsum_zero,Complex.zero_re,add_zero]
    apply sum_eq_zero
    intro m hm
    exact if_neg (fun hh => hc (product_residues_compatible ho1 ho2 hh.1 hh.2))

/-- The mixed and coprime counts are literal; no main term is silently replaced. -/
def poissonCenteredExpression (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  crtZeroFrequency M d1 d2 n1 n2 +
    (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re -
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => (m*n2).Coprime d2)/(d2.totient:ℝ) -
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => (m*n1).Coprime d1) (fun m => Nat.ModEq d2 (m*n2) 2)/(d1.totient:ℝ) +
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => (m*n1).Coprime d1) (fun m => (m*n2).Coprime d2)/
      ((d1.totient:ℝ)*(d2.totient:ℝ))

theorem weightedCenteredCorrelation_eq_poisson {M : ℝ} (hM : 0 < M)
    {d1 d2 n1 n2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (ho1 : d1.Coprime 2) (ho2 : d2.Coprime 2) :
    weightedCenteredCorrelation (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      d1 d2 n1 n2 = poissonCenteredExpression M d1 d2 n1 n2 := by
  rw [weightedCenteredCorrelation_eq_four_counts,weighted_residue_pair_eq_poisson hM hd1 hd2 ho1 ho2]
  rfl

/-- Actual CRT Fourier phases inside the original common-q, complex-g square.
The nonzero modes have not been estimated or replaced by their absolute values. -/
theorem smoothWeightedBlockEnergy_eq_poisson {M : ℝ} (hM : 0 < M)
    (P D : Finset ℕ) (R S : ℝ) (g : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2) :
    smoothWeightedBlockEnergy P D R S g M =
      (∑ q ∈ factorRange R,
        ∑ t1 ∈ P.product (factorRange S), ∑ t2 ∈ P.product (factorRange S),
          if q*t1.2 ∈ D ∧ q*t2.2 ∈ D then
            (q:ℂ)*(g t1.2*conj (g t2.2))*
              (poissonCenteredExpression M (q*t1.2) (q*t2.2) t1.1 t2.1:ℂ)
          else 0).re := by
  rw [smoothWeightedBlockEnergy_eq_correlations]
  congr 1
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro t1 ht1
  apply sum_congr rfl
  intro t2 ht2
  by_cases hc : q*t1.2 ∈ D ∧ q*t2.2 ∈ D
  · rw [if_pos hc,if_pos hc,
      weightedCenteredCorrelation_eq_poisson hM (hD _ hc.1).1 (hD _ hc.2).1
        (hD _ hc.1).2 (hD _ hc.2).2]
  · rw [if_neg hc,if_neg hc]

#print axioms weightedCenteredCorrelation_eq_four_counts
#print axioms weighted_residue_pair_eq_poisson
#print axioms smoothWeightedBlockEnergy_eq_poisson
end TwinH2.Linnik
