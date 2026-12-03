import H2SplitDistributionStrongBand

/-! Removing the diagonal, short shifts and large common factors from
the original signed nonzero sum in the fixed strong split. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
namespace TwinH2.Linnik

private theorem gcd_partition (P D : Finset ℕ) (R S G : ℕ) (g : ℕ → ℂ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g (fun _ _ _ => True) F =
      commonWeightedPairSum P D R S g (fun _ r s => r.gcd s < G) F +
      commonWeightedPairSum P D R S g (fun _ r s => G ≤ r.gcd s) F := by
  unfold commonWeightedPairSum
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro q _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro r _
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro s _
  by_cases h : r.gcd s < G
  · have h' : ¬ G ≤ r.gcd s := not_le.mpr h
    simp [h,h']
  · have h' : G ≤ r.gcd s := le_of_not_gt h
    simp [h,h']

private theorem kernel_congr_on (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F U : ℕ → ℕ → ℕ → ℕ → ℝ)
    (he : ∀ d e, ∀ n ∈ P, ∀ k ∈ P, F d e n k=U d e n k) :
    commonWeightedPairSum P D R S g keep F = commonWeightedPairSum P D R S g keep U := by
  unfold commonWeightedPairSum
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  by_cases hd : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s
  · rw [if_pos hd,if_pos hd]
    congr 1
    exact sum_congr rfl fun n hn => sum_congr rfl fun k hk => by rw [he _ _ n hn k hk]
  · rw [if_neg hd,if_neg hd]

private theorem remove_gcd_one (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ 1 ≤ r.gcd s) F =
      commonWeightedPairSum P D R S g keep F := by
  unfold commonWeightedPairSum
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro r hr
  apply sum_congr rfl; intro s _
  have h : 1 ≤ r.gcd s := Nat.gcd_pos_of_pos_left s (mem_Icc.mp hr).1
  simp only [h,and_true]

def farSmallGcdSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun _ r s => r.gcd s < G)
    (fun d e n k => if n+B < k ∨ k+B < n then nonzeroPairContribution M d e n k else 0)

/-- Exact disjoint decomposition on the existing carrier: all equal short
variables, near unequal variables at small gcd, and every unequal pair
at large gcd. L is any bound for a short difference. -/
theorem untruncated_sub_farSmallGcd (P D : Finset ℕ) (R S B G L : ℕ) (g : ℕ → ℂ) (M : ℝ)
    (hspan : ∀ n ∈ P, ∀ k ∈ P, n ≤ k+L) :
    commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M) -
      farSmallGcdSigned P D R S B G g M =
      diagonalSignedNonzero P D R S g (fun _ _ _ => True) M +
      strictBandSigned P D R S B 1 g (fun _ r s => r.gcd s < G) M +
      strictBandSigned P D R S L G g (fun _ _ _ => True) M := by
  let F := nonzeroPairContribution M
  let E := fun d e n k => if n=k then F d e n k else 0
  let W := fun U d e n k => if (n < k ∧ k ≤ n+U) ∨ (k < n ∧ n ≤ k+U) then F d e n k else 0
  let Z := fun d e n k => if n+B < k ∨ k+B < n then F d e n k else 0
  let low := fun (_q r s : ℕ) => r.gcd s < G
  let high := fun (_q r s : ℕ) => G ≤ r.gcd s
  let A := commonWeightedPairSum P D R S g
  have hlow : A low F = A low E + A low (W B) + A low Z := by
    dsimp only [A]
    rw [← commonWeightedPairSum_add,← commonWeightedPairSum_add]
    apply kernel_congr_on; intro d e n _ k _
    dsimp only [E,W,Z]
    by_cases heq : n=k
    · subst k
      simp
    · by_cases hn : (n < k ∧ k ≤ n+B) ∨ (k < n ∧ n ≤ k+B)
      · have hf : ¬ (n+B < k ∨ k+B < n) := by omega
        simp [heq,hn,hf]
      · have hf : n+B < k ∨ k+B < n := by omega
        simp [heq,hn,hf]
  have hhigh : A high F = A high E + A high (W L) := by
    dsimp only [A]
    rw [← commonWeightedPairSum_add]
    apply kernel_congr_on; intro d e n hn k hk
    dsimp only [E,W]
    by_cases heq : n=k
    · subst k
      simp
    · have h₁ := hspan n hn k hk
      have h₂ := hspan k hk n hn
      have hnear : (n < k ∧ k ≤ n+L) ∨ (k < n ∧ n ≤ k+L) := by omega
      simp [heq,hnear]
  have hsum : A (fun _ _ _ => True) F = A low F + A high F := gcd_partition P D R S G g F
  have heq : A (fun _ _ _ => True) E = A low E + A high E := gcd_partition P D R S G g E
  have hone : strictBandSigned P D R S B 1 g low M = A low (W B) :=
    remove_gcd_one P D R S g low (W B)
  have hall : strictBandSigned P D R S L G g (fun _ _ _ => True) M = A high (W L) := by
    simp only [strictBandSigned,true_and,A,high,W,F]
  change A (fun _ _ _ => True) F-A low Z =
    A (fun _ _ _ => True) E + strictBandSigned P D R S B 1 g low M +
      strictBandSigned P D R S L G g (fun _ _ _ => True) M
  rw [hsum,hlow,hhigh,heq,hone,hall]
  abel

/-- In the .565 strong strip the single remaining sum has small gcd and
a far short-variable difference. This bound is unconditional at each of the
two smooth scales, with one numerical constant for every admissible angle. -/
theorem strong_remainder_log62 :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ, 1/10 ≤ a → a ≤ 14/100 → ∀ M : ℝ,
      Y^(1-a) ≤ M → M ≤ 2*Y^(1-a) → ∀ g : ℕ → ℂ,
      (∀ s ∈ Icc 1 ⌊Y^(468/1000:ℝ)⌋₊, ‖g s‖ ≤ 1) →
      let P := TwinH2.boxPrimes (Y^a)
      let D := strongHighModuli Y
      let R := ⌊Y^(97/1000:ℝ)⌋₊
      let S := ⌊Y^(468/1000:ℝ)⌋₊
      let B := ⌊Y^(a-1/1000)⌋₊
      let G := ⌈2*Y^(1/1000:ℝ)⌉₊
      ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution M) -
        farSmallGcdSigned P D R S B G g M‖ ≤ 3*(Y^(1+a)/(log Y)^62) := by
  have hband := strong_band_log62 (η := 1/1000) (by norm_num)
  filter_upwards [hband,strong_diagonal_log62,eventually_ge_atTop (1:ℝ)] with Y hB hD hY
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  intro a ha hA M hM₁ hM₂ g hg
  dsimp only
  let P := TwinH2.boxPrimes (Y^a)
  let D := strongHighModuli Y
  let R := ⌊Y^(97/1000:ℝ)⌋₊
  let S := ⌊Y^(468/1000:ℝ)⌋₊
  let B := ⌊Y^(a-1/1000)⌋₊
  let G := ⌈2*Y^(1/1000:ℝ)⌉₊
  let L := ⌈Y^a⌉₊
  have hN : 1 ≤ Y^a := Real.one_le_rpow hY (by linarith)
  have hLL : Y^a ≤ (L:ℝ) := Nat.le_ceil _
  have hLU : (L:ℝ) ≤ 2*Y^a := by
    have hh := (Nat.ceil_lt_add_one (Real.rpow_nonneg hY0.le a)).le
    dsimp only [L]; linarith
  have hGnorm : 2*Y^(1/1000:ℝ) ≤ (G:ℝ) := Nat.le_ceil _
  have hη : (0:ℝ) < Y^(1/1000:ℝ) := Real.rpow_pos_of_pos hY0 _
  have hG : 0 < G := by exact_mod_cast (by linarith : (0:ℝ)<G)
  have hspan (n : ℕ) (hn : n ∈ P) (k : ℕ) (hk : k ∈ P) : n ≤ k+L := by
    have h₁ : (n:ℝ) ≤ ⌊2*Y^a⌋₊ := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2
    have h₂ := h₁.trans (Nat.floor_le (by positivity : (0:ℝ)≤2*Y^a))
    have h₃ := (mem_filter.mp hk).2.1
    exact_mod_cast (by linarith : (n:ℝ) ≤ k+(L:ℝ))
  have hsmall : (↑(B/1):ℝ) ≤ Y^(a-1/1000) := by
    simp only [Nat.div_one,B]
    exact Nat.floor_le (Real.rpow_nonneg hY0.le _)
  have hlarge : (↑(L/G):ℝ) ≤ Y^(a-1/1000) := by
    calc
      _ ≤ (L:ℝ)/(G:ℝ) := Nat.cast_div_le
      _ ≤ (2*Y^a)/(2*Y^(1/1000:ℝ)) := div_le_div₀ (by positivity) hLU (by positivity) hGnorm
      _ = _ := by rw [Real.rpow_sub hY0]; field_simp
  have hd := hD a ha hA M hM₁ hM₂ g hg (fun _ _ _ => True)
  have hn := hB a ha hA M hM₁ hM₂ B 1 (by decide) hsmall g hg (fun _ r s => r.gcd s < G)
  have hl := hB a ha hA M hM₁ hM₂ L G hG hlarge g hg (fun _ _ _ => True)
  rw [untruncated_sub_farSmallGcd P D R S B G L g M hspan]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hd hn)) hl).trans_eq (by ring))

#print axioms untruncated_sub_farSmallGcd
#print axioms strong_remainder_log62
end TwinH2.Linnik

