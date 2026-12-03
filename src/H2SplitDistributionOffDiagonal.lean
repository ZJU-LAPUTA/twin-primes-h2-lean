import H2SplitDistributionBand
import H2LinnikModeSums
import H2CommonGcdWeight

/-! Absolute estimates for a strict short shift in the original signed
Poisson sum, uniform in a lower bound on the actual common factor. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

def strictUpperSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ G ≤ r.gcd s)
    (fun d₁ d₂ n k => if n < k ∧ k ≤ n+B then nonzeroPairContribution M d₁ d₂ n k else 0)

private def positivePhysical (m n B G q r s k : ℕ) : ℝ :=
  if m=0 then 0 else (strictBandResidueAtom m n B G q r s k : ℝ)

private def positiveZero (n B G q r s k : ℕ) : ℝ :=
  if G ≤ r.gcd s ∧ n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*r.gcd s) n k then
    (q : ℝ)/((q*r).lcm (q*s) : ℝ) else 0

private theorem physical_nonneg (m n B G q r s k : ℕ) :
    0 ≤ positivePhysical m n B G q r s k := by
  unfold positivePhysical
  split_ifs <;> positivity

private theorem zero_nonneg (n B G q r s k : ℕ) : 0 ≤ positiveZero n B G q r s k := by
  unfold positiveZero
  split_ifs <;> positivity

private theorem strict_point {M : ℝ} (hM : 0 < M) (n k B G q r s : ℕ)
    (h₁ : 0 < q*r ∧ (q*r).Coprime 2) (h₂ : 0 < q*s ∧ (q*s).Coprime 2) (hG : G ≤ r.gcd s) :
    (q : ℝ)*|if n < k ∧ k ≤ n+B then nonzeroPairContribution M (q*r) (q*s) n k else 0| ≤
      (∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k) +
      (M*|dyadicCutoffMass|)*positiveZero n B G q r s k := by
  have hpos : 0 ≤ ∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k :=
    sum_nonneg fun m _ => physical_nonneg ..
  by_cases hb : n < k ∧ k ≤ n+B
  · rw [if_pos hb]
    let W := weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      (fun m => Nat.ModEq (q*r) (m*n) 2) (fun m => Nat.ModEq (q*s) (m*k) 2)
    have hW : 0 ≤ W := by
      apply sum_nonneg; intro m _
      split_ifs <;> first | exact scaledDyadicCutoff_nonneg _ _ | exact le_rfl
    have hsum : (q : ℝ)*W ≤ ∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k := by
      dsimp only [W,weightedPairCount]
      rw [mul_sum]
      apply sum_le_sum; intro m _
      by_cases hco : Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*k) 2
      · rw [if_pos hco]
        by_cases hm : m = 0
        · have he : scaledDyadicCutoff M m = 0 := by
            by_contra hne
            have hh := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hne).1
            rw [hm,Nat.cast_zero] at hh
            linarith
          rw [he,mul_zero]
          exact physical_nonneg ..
        · simp only [positivePhysical,if_neg hm,strictBandResidueAtom]
          rw [if_pos ⟨h₁.2,hG,hb.1,hb.2,hco.1,hco.2⟩]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (scaledDyadicCutoff_le_one M m)
            (Nat.cast_nonneg q)
      · rw [if_neg hco,mul_zero]
        exact physical_nonneg ..
    have hz : (q : ℝ)*|crtZeroFrequency M (q*r) (q*s) n k| ≤
        (M*|dyadicCutoffMass|)*positiveZero n B G q r s k := by
      unfold crtZeroFrequency
      split_ifs with hcomp
      · have hc := hcomp.2.2
        rw [Nat.gcd_mul_left] at hc
        unfold positiveZero
        rw [if_pos ⟨hG,hb.1,hb.2,hc⟩,abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ M/((q*r).lcm (q*s) : ℝ))]
        exact le_of_eq (by ring)
      · rw [abs_zero,mul_zero]
        exact mul_nonneg (by positivity) (zero_nonneg ..)
    have hw := weighted_residue_pair_eq_poisson (n1 := n) (n2 := k) hM h₁.1 h₂.1 h₁.2 h₂.2
    change W = crtZeroFrequency M (q*r) (q*s) n k + nonzeroPairContribution M (q*r) (q*s) n k at hw
    have herr : |nonzeroPairContribution M (q*r) (q*s) n k| ≤ W+|crtZeroFrequency M (q*r) (q*s) n k| := by
      calc
        _ = |W-crtZeroFrequency M (q*r) (q*s) n k| := by rw [hw]; congr 1; ring
        _ ≤ _ := by simpa only [abs_of_nonneg hW] using abs_sub W (crtZeroFrequency M (q*r) (q*s) n k)
    apply (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg q)).trans
    rw [mul_add]
    exact add_le_add hsum hz
  · rw [if_neg hb,abs_zero,mul_zero]
    exact add_nonneg hpos (mul_nonneg (by positivity) (zero_nonneg ..))

private theorem rotate4 {α β γ δ V : Type*} [AddCommMonoid V]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ) (F : α → β → γ → δ → V) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem physical_sum (P : Finset ℕ) (R S B G T : ℕ) (hG : 0 < G) (M : ℝ)
    (hP : ∀ n ∈ P, 3 ≤ n)
    (hT : ∀ m ∈ dyadicCutoffNatSupport M, m ≠ 0 → ∀ n ∈ P, (m*n-2).divisors.card ≤ T) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
      ∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k) ≤
      (P.card : ℝ)*(B/G : ℕ)*(dyadicCutoffNatSupport M).card*(T : ℝ)^4 := by
  let J := dyadicCutoffNatSupport M
  let A := fun q r s n k m => positivePhysical m n B G q r s k
  have hmrow (m n : ℕ) (hm : m ∈ J) (hn : n ∈ P) :
      (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ k ∈ P, ∑ s ∈ Icc 1 S, A q r s n k m)
      ≤ (B/G : ℕ)*(T : ℝ)^4 := by
    by_cases hz : m=0
    · simp [A,positivePhysical,hz]; positivity
    · have hprod (i : ℕ) (hi : i ∈ P) : 2 < m*i :=
        lt_of_lt_of_le (hP i hi) (Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hz))
      have hh := strictBandResidue_sum_le P (Icc 1 S) R m n B G T hG (hprod n hn)
        (fun i hi => ⟨hprod i hi,hT m hm hz i hi⟩)
      have hh' : (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ k ∈ P, ∑ s ∈ Icc 1 S,
          strictBandResidueAtom m n B G q r s k) ≤ (B/G)*T^4 := by
        apply hh.trans
        calc
          _ ≤ T^3*((B/G)*T) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hT m hm hz n hn) 3)
          _ = _ := by ring
      dsimp only [A,positivePhysical]
      simp only [if_neg hz]
      exact_mod_cast hh'
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ m ∈ J, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
        A q r s n k m := sum_congr rfl fun q _ => sum_congr rfl fun r _ => rotate4 _ _ _ _ _
    _ = ∑ q ∈ Icc 1 R, ∑ m ∈ J, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
        A q r s n k m := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ m ∈ J, ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
        A q r s n k m := sum_comm
    _ ≤ ∑ _m ∈ J, ∑ _n ∈ P, (B/G : ℕ)*(T : ℝ)^4 := by
      apply sum_le_sum; intro m hm
      rw [rotate4]
      apply sum_le_sum; intro n hn
      refine le_trans (le_of_eq ?_) (hmrow m n hm hn)
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [sum_const,nsmul_eq_mul,J]; ring

private theorem zero_row (P : Finset ℕ) (n B G q r s : ℕ) (hG : 0 < G) (hq : 0 < q) :
    (∑ k ∈ P, positiveZero n B G q r s k) ≤ (B/G : ℕ)/((q*r).lcm (q*s) : ℝ) := by
  by_cases hGt : G ≤ r.gcd s
  · have ht : 0 < r.gcd s := lt_of_lt_of_le hG hGt
    let J := P.filter (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*r.gcd s) n k)
    have he : (∑ k ∈ P, positiveZero n B G q r s k) =
        (J.card : ℝ)*((q : ℝ)/((q*r).lcm (q*s) : ℝ)) := by
      simp only [positiveZero,hGt,true_and,← sum_filter,sum_const,nsmul_eq_mul,J]
    have hcount := strictBandResidues_card P n B (q*r.gcd s) (Nat.mul_pos hq ht)
    have hpay : q*(B/(q*r.gcd s)) ≤ B/G := by
      apply le_trans _ (Nat.div_le_div_left hGt hG)
      rw [Nat.mul_comm q (r.gcd s),← Nat.div_div_eq_div_mul]
      apply Nat.mul_div_le
    have hcount' : J.card*q ≤ B/G := by
      rw [Nat.mul_comm J.card q]
      exact (Nat.mul_le_mul_left q hcount).trans hpay
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount') (Nat.cast_nonneg _)
  · simp only [positiveZero,hGt,false_and,if_false,sum_const_zero]; positivity

private theorem reciprocal_sum (R S : ℕ) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/((q*r).lcm (q*s) : ℝ)) ≤
      (1+log (R:ℝ))*(1+log (S:ℝ))^3 := by
  have hS := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  have hR := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log R
  have hH : commonHarmonic S ≤ 1+log (S:ℝ) := hS
  have hnon := commonHarmonic_nonneg S
  have hpair : (∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/(r.lcm s : ℝ)) ≤ (1+log (S:ℝ))^3 := by
    have hc := common_gcd_pair_weight_le 1 S (by norm_num) (fun _ => 1) (fun _ => by norm_num)
    simp only [Nat.cast_one,one_mul,mul_one] at hc
    apply hc.trans
    calc
      _ = (commonHarmonic S)^3 := by unfold commonHarmonic; ring
      _ ≤ _ := pow_le_pow_left₀ hnon hH _
  calc
    _ = ∑ q ∈ Icc 1 R, (1/(q:ℝ))*(∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/(r.lcm s : ℝ)) := by
      simp only [Nat.lcm_mul_left,Nat.cast_mul,mul_sum,one_div,mul_inv]
    _ ≤ ∑ q ∈ Icc 1 R, (1/(q:ℝ))*(1+log (S:ℝ))^3 := by
      exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left hpair (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hR (pow_nonneg (hnon.trans hH) _)

private theorem zero_sum (P : Finset ℕ) (R S B G : ℕ) (hG : 0 < G) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
      positiveZero n B G q r s k) ≤ (P.card : ℝ)*(B/G : ℕ)*(1+log (R:ℝ))*(1+log (S:ℝ))^3 := by
  calc
    _ ≤ ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ _n ∈ P,
        (B/G : ℕ)/((q*r).lcm (q*s) : ℝ) := by
      apply sum_le_sum; intro q hq
      apply sum_le_sum; intro r _
      apply sum_le_sum; intro s _
      apply sum_le_sum; intro n _
      exact zero_row P n B G q r s hG (mem_Icc.mp hq).1
    _ = ((P.card : ℝ)*(B/G : ℕ))*
        ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/((q*r).lcm (q*s) : ℝ) := by
      simp only [sum_const,nsmul_eq_mul,mul_sum,div_eq_mul_inv,mul_assoc,one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (reciprocal_sum R S) (by positivity)).trans_eq (by ring)

/-- A finite bound for the positive half of the short-prime off-diagonal.
Here T bounds τ(mn−2) only for the finite integer points in the original
cutoff. The factor ⌊B/G⌋ is exact. -/
theorem strictUpperSigned_le (P D : Finset ℕ) (R S B G T : ℕ) (hG : 0 < G)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hM : 0 < M)
    (hP : ∀ n ∈ P, 3 ≤ n) (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2)
    (hg : ∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1)
    (hT : ∀ m ∈ dyadicCutoffNatSupport M, m ≠ 0 → ∀ n ∈ P, (m*n-2).divisors.card ≤ T) :
    ‖strictUpperSigned P D R S B G g keep M‖ ≤
      (P.card : ℝ)*(B/G : ℕ)*(((dyadicCutoffNatSupport M).card : ℝ)*(T : ℝ)^4+
        (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3) := by
  let F := fun q r s n k => (∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k)+
    (M*|dyadicCutoffMass|)*positiveZero n B G q r s k
  have hpos : ∀ q r s n k, 0 ≤ F q r s n k := fun q r s n k =>
    add_nonneg (sum_nonneg fun _ _ => physical_nonneg ..) (mul_nonneg (by positivity) (zero_nonneg ..))
  have hnorm : ‖strictUpperSigned P D R S B G g keep M‖ ≤
      ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P, F q r s n k := by
    unfold strictUpperSigned commonWeightedPairSum
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro q _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro s hs
    by_cases hd : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s ∧ G ≤ r.gcd s
    · rw [if_pos hd]
      let E := fun n k => if n < k ∧ k ≤ n+B then nonzeroPairContribution M (q*r) (q*s) n k else 0
      have he : ‖g r*star (g s)‖ ≤ 1 := by
        rw [norm_mul,norm_star]
        simpa using mul_le_mul (hg r hr) (hg s hs) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have hcoe : ‖(q : ℂ)*(g r*star (g s))‖ ≤ (q : ℝ) := by
        rw [norm_mul,Complex.norm_natCast]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q)
      change ‖(q : ℂ)*(g r*star (g s))*(∑ n ∈ P, ∑ k ∈ P, (E n k : ℂ))‖ ≤ _
      simp only [← Complex.ofReal_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hcoe ⊢
      have hinner : |∑ n ∈ P, ∑ k ∈ P, E n k| ≤ ∑ n ∈ P, ∑ k ∈ P, |E n k| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => abs_sum_le_sum_abs _ _)
      apply (mul_le_mul hcoe hinner (abs_nonneg _) (Nat.cast_nonneg _)).trans
      simp only [mul_sum]
      exact sum_le_sum fun n _ => sum_le_sum fun k _ =>
        strict_point hM n k B G q r s (hD _ hd.1) (hD _ hd.2.1) hd.2.2.2
    · rw [if_neg hd,norm_zero]
      exact sum_nonneg fun n _ => sum_nonneg fun k _ => hpos q r s n k
  apply hnorm.trans
  simp only [F,sum_add_distrib,← mul_sum]
  exact (add_le_add (physical_sum P R S B G T hG M hP hT)
    (mul_le_mul_of_nonneg_left (zero_sum P R S B G hG) (by positivity))).trans_eq (by ring)


private theorem nonzero_comm {M : ℝ} (hM : 0 < M) {d e : ℕ}
    (hd : 0 < d ∧ d.Coprime 2) (he : 0 < e ∧ e.Coprime 2) (n k : ℕ) :
    nonzeroPairContribution M d e n k = nonzeroPairContribution M e d k n := by
  have identity (b c i j : ℕ) (hb : 0 < b ∧ b.Coprime 2) (hc : 0 < c ∧ c.Coprime 2) :
      nonzeroPairContribution M b c i j =
        weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
          (fun m => Nat.ModEq b (m*i) 2) (fun m => Nat.ModEq c (m*j) 2) -
          crtZeroFrequency M b c i j := by
    have hh := weighted_residue_pair_eq_poisson (n1 := i) (n2 := j) hM hb.1 hc.1 hb.2 hc.2
    change _ = _ + nonzeroPairContribution M b c i j at hh
    linarith only [hh]
  have flip (b c i j : ℕ) (h : crtCompatible b c i j) : crtCompatible c b j i := by
    exact ⟨h.2.1,h.1,by simpa only [Nat.gcd_comm c b] using h.2.2.symm⟩
  have hiff : crtCompatible d e n k ↔ crtCompatible e d k n := ⟨flip d e n k,flip e d k n⟩
  rw [identity d e n k hd he,identity e d k n he hd]
  unfold crtZeroFrequency weightedPairCount
  rw [propext hiff,Nat.lcm_comm d e]
  simp only [and_comm]

def strictLowerSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ G ≤ r.gcd s)
    (fun d e n k => if k < n ∧ n ≤ k+B then nonzeroPairContribution M d e n k else 0)

theorem strictLowerSigned_eq_star (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hM : 0 < M)
    (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2) :
    strictLowerSigned P D R S B G g keep M =
      star (strictUpperSigned P D R S B G g (fun q r s => keep q s r) M) := by
  unfold strictLowerSigned strictUpperSigned commonWeightedPairSum
  simp only [star_sum]
  apply sum_congr rfl; intro q _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  have hf : (q*s ∈ D ∧ q*r ∈ D ∧ keep q r s ∧ G ≤ s.gcd r) ↔
      (q*r ∈ D ∧ q*s ∈ D ∧ keep q r s ∧ G ≤ r.gcd s) := by
    rw [Nat.gcd_comm s r]
    tauto
  by_cases h : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s ∧ G ≤ r.gcd s
  · rw [if_pos h,if_pos (hf.mpr h)]
    have hi : (∑ n ∈ P, ∑ k ∈ P, if k < n ∧ n ≤ k+B then nonzeroPairContribution M (q*r) (q*s) n k else 0) =
        ∑ n ∈ P, ∑ k ∈ P, if n < k ∧ k ≤ n+B then nonzeroPairContribution M (q*s) (q*r) n k else 0 := by
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl; intro n _
      apply sum_congr rfl; intro k _
      rw [nonzero_comm hM (hD _ h.1) (hD _ h.2.1)]
    simp only [← Complex.ofReal_sum]
    rw [hi]
    simp [mul_left_comm,mul_assoc]
  · simp only [if_neg h,if_neg (hf.not.mpr h),star_zero]

/-- The literal two-sided strict band at both short indices. -/
def strictBandSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ G ≤ r.gcd s)
    (fun d e n k => if (n < k ∧ k ≤ n+B) ∨ (k < n ∧ n ≤ k+B)
      then nonzeroPairContribution M d e n k else 0)

theorem strictBandSigned_le (P D : Finset ℕ) (R S B G T : ℕ) (hG : 0 < G)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hM : 0 < M)
    (hP : ∀ n ∈ P, 3 ≤ n) (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2)
    (hg : ∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1)
    (hT : ∀ m ∈ dyadicCutoffNatSupport M, m ≠ 0 → ∀ n ∈ P, (m*n-2).divisors.card ≤ T) :
    ‖strictBandSigned P D R S B G g keep M‖ ≤
      2*((P.card : ℝ)*(B/G : ℕ)*(((dyadicCutoffNatSupport M).card : ℝ)*(T : ℝ)^4+
        (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3)) := by
  have hs : strictBandSigned P D R S B G g keep M = strictUpperSigned P D R S B G g keep M+
      strictLowerSigned P D R S B G g keep M := by
    unfold strictBandSigned strictUpperSigned strictLowerSigned
    rw [← commonWeightedPairSum_add]
    congr 1
    funext d e n k
    by_cases h : n < k ∧ k ≤ n+B
    · have h' : ¬ (k < n ∧ n ≤ k+B) := by omega
      simp [h,h']
    · simp [h]
  rw [hs,strictLowerSigned_eq_star P D R S B G g keep M hM hD]
  apply (norm_add_le _ _).trans
  rw [norm_star,two_mul]
  exact add_le_add (strictUpperSigned_le P D R S B G T hG g keep M hM hP hD hg hT)
    (strictUpperSigned_le P D R S B G T hG g (fun q r s => keep q s r) M hM hP hD hg hT)

#print axioms strictUpperSigned_le
#print axioms strictLowerSigned_eq_star
#print axioms strictBandSigned_le
end TwinH2.Linnik

