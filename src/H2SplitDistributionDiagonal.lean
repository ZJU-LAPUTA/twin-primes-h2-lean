import H2LinnikModeSums
import H2CommonGcdWeight
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge

/-! Removal of the equal-short-prime part of the actual nonzero-frequency
contribution by counting three divisors of the shifted product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

private theorem rotate_sum {α β γ δ V : Type*} [AddCommMonoid V]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (F : α → β → γ → δ → V) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) =
    ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

private theorem sum_divisor_indicator (A : Finset ℕ) {y : ℕ} (hy : y ≠ 0) :
    (∑ d ∈ A, if d ∣ y then (1 : ℝ) else 0) ≤ (y.divisors.card : ℝ) := by
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hy⟩

/-- For fixed long variable and equal short variables, every surviving
q,s₁,s₂ divides the same positive shifted product. -/
theorem diagonal_residue_divisor_bound (R S m n : ℕ) (hmn : 2 < m*n) :
    (∑ q ∈ Icc 1 R, ∑ s₁ ∈ Icc 1 S, ∑ s₂ ∈ Icc 1 S,
      if Nat.ModEq (q*s₁) (m*n) 2 ∧ Nat.ModEq (q*s₂) (m*n) 2
      then (q : ℝ) else 0) ≤ (R : ℝ)*((m*n-2).divisors.card : ℝ)^3 := by
  let y := m*n-2
  have hy : y ≠ 0 := by dsimp [y]; omega
  let I := fun d : ℕ => if d ∣ y then (1 : ℝ) else 0
  have hI : ∀ d, 0 ≤ I d := fun d => by dsimp [I]; split_ifs <;> norm_num
  have hq := sum_divisor_indicator (Icc 1 R) hy
  have hs := sum_divisor_indicator (Icc 1 S) hy
  calc
    _ ≤ ∑ q ∈ Icc 1 R, ∑ s₁ ∈ Icc 1 S, ∑ s₂ ∈ Icc 1 S,
        (R : ℝ)*I q*I s₁*I s₂ := by
      apply sum_le_sum
      intro q hq'
      apply sum_le_sum
      intro s₁ _
      apply sum_le_sum
      intro s₂ _
      split_ifs with h
      · have h₁ : q*s₁ ∣ y := h.1.symm.dvd'
        have h₂ : q*s₂ ∣ y := h.2.symm.dvd'
        simp only [I,if_pos ((dvd_mul_right q s₁).trans h₁),
          if_pos ((dvd_mul_left s₁ q).trans h₁),if_pos ((dvd_mul_left s₂ q).trans h₂),mul_one]
        exact_mod_cast (mem_Icc.mp hq').2
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hI _)) (hI _)) (hI _)
    _ = (R : ℝ)*(∑ q ∈ Icc 1 R, I q)*(∑ s ∈ Icc 1 S, I s)*(∑ s ∈ Icc 1 S, I s) := by
      simp only [← mul_sum,← sum_mul]
    _ ≤ (R : ℝ)*(y.divisors.card : ℝ)*(y.divisors.card : ℝ)*(y.divisors.card : ℝ) := by
      have h₁ : (∑ q ∈ Icc 1 R, I q) ≤ (y.divisors.card : ℝ) := hq
      have h₂ : (∑ s ∈ Icc 1 S, I s) ≤ (y.divisors.card : ℝ) := hs
      gcongr
    _ = _ := by ring

private theorem divisor_cube_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ X : ℝ, (k : ℝ) ≤ X →
      (k.divisors.card : ℝ)^3 ≤ C*X^ε := by
  obtain ⟨C,hC,hk⟩ := divisors_completion_loss (show 0 < ε/3 by linarith)
  refine ⟨C^3,by positivity,?_⟩
  intro k hkpos X hX
  have hR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hlog := Real.log_nonneg hR
  have hdiv : (k.divisors.card : ℝ) ≤ C*(k : ℝ)^(ε/3) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*Real.log k)).trans
      (hk k hkpos)
  calc
    _ ≤ (C*(k : ℝ)^(ε/3))^3 := by gcongr
    _ = C^3*(k : ℝ)^ε := by
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
      congr 2
      norm_num
    _ ≤ C^3*X^ε := by gcongr

private def diagonalW (M : ℝ) (d₁ d₂ n : ℕ) : ℝ :=
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => Nat.ModEq d₁ (m*n) 2) (fun m => Nat.ModEq d₂ (m*n) 2)

private theorem diagonalW_nonneg (M : ℝ) (d₁ d₂ n : ℕ) : 0 ≤ diagonalW M d₁ d₂ n := by
  unfold diagonalW weightedPairCount
  apply sum_nonneg
  intro m _
  split_ifs <;> first | exact scaledDyadicCutoff_nonneg _ _ | exact le_rfl

private theorem diagonal_nonzero_abs {M : ℝ} (hM : 0 < M) {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ho₁ : d₁.Coprime 2) (ho₂ : d₂.Coprime 2) (n : ℕ) :
    |nonzeroPairContribution M d₁ d₂ n n| ≤
      diagonalW M d₁ d₂ n + (M*|dyadicCutoffMass|)/(d₁.lcm d₂ : ℝ) := by
  have hw := weighted_residue_pair_eq_poisson (n1 := n) (n2 := n) hM hd₁ hd₂ ho₁ ho₂
  change diagonalW M d₁ d₂ n = crtZeroFrequency M d₁ d₂ n n + nonzeroPairContribution M d₁ d₂ n n at hw
  have hz : |crtZeroFrequency M d₁ d₂ n n| ≤ (M*|dyadicCutoffMass|)/(d₁.lcm d₂ : ℝ) := by
    unfold crtZeroFrequency
    split_ifs
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ M/(d₁.lcm d₂ : ℝ))]
      exact le_of_eq (by ring)
    · rw [abs_zero]; positivity
  calc
    _ = |diagonalW M d₁ d₂ n-crtZeroFrequency M d₁ d₂ n n| := by rw [hw]; congr 1; ring
    _ ≤ |diagonalW M d₁ d₂ n|+|crtZeroFrequency M d₁ d₂ n n| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg (diagonalW_nonneg ..)]; gcongr

private theorem diagonalW_sum {M X K : ℝ} (hM : 0 < M) (hK : 0 ≤ K)
    (R S n : ℕ) (hn : 3 ≤ n)
    (hprod : ∀ m ∈ dyadicCutoffNatSupport M, ((m*n : ℕ) : ℝ) ≤ X)
    (hτ : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ X → (k.divisors.card : ℝ)^3 ≤ K) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S,
      (q : ℝ)*diagonalW M (q*r) (q*s) n) ≤
      ((dyadicCutoffNatSupport M).card : ℝ)*R*K := by
  simp only [diagonalW,weightedPairCount,mul_sum]
  rw [rotate_sum]
  calc
    _ ≤ ∑ _m ∈ dyadicCutoffNatSupport M, (R : ℝ)*K := by
      apply sum_le_sum
      intro m hm
      by_cases hz : scaledDyadicCutoff M m=0
      · simp only [hz,ite_self,mul_zero,sum_const_zero]; positivity
      have hmpos : 0 < m := by
        have hlow := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
        by_contra! h
        have he : m = 0 := by omega
        rw [he,Nat.cast_zero] at hlow
        linarith
      have hmn : 2 < m*n := by
        have he := Nat.le_mul_of_pos_left n hmpos
        omega
      have hy := hτ (m*n-2) (by omega) ((by exact_mod_cast Nat.sub_le (m*n) 2 :
          ((m*n-2 : ℕ) : ℝ) ≤ ((m*n : ℕ) : ℝ)).trans (hprod m hm))
      calc
        _ ≤ ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S,
            if Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*n) 2 then (q : ℝ) else 0 := by
          apply sum_le_sum; intro q _
          apply sum_le_sum; intro r _
          apply sum_le_sum; intro s _
          split_ifs
          · simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (scaledDyadicCutoff_le_one M m) (Nat.cast_nonneg q)
          · simp only [mul_zero,le_refl]
        _ ≤ _ := (diagonal_residue_divisor_bound R S m n hmn).trans
          (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring

private theorem diagonal_lcm_sum (R S : ℕ) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S,
      (q : ℝ)/((q*r).lcm (q*s) : ℝ)) ≤ (R : ℝ)*(1+Real.log (S : ℝ))^3 := by
  have hh := common_gcd_lcm_sum_le R S (fun _ => 1) (fun _ => by norm_num)
  simp only [mul_one,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hh
  calc
    _ ≤ _ := hh
    _ = (1+Real.log (S : ℝ))^2*((∑ h ∈ Icc 1 S, 1/(h : ℝ))*(R : ℝ)) := by
      simp only [sum_mul]
    _ ≤ (1+Real.log (S : ℝ))^2*((1+Real.log (S : ℝ))*(R : ℝ)) := by
      gcongr
      exact BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
    _ = _ := by ring

/-- The literal signed nonzero-frequency projection with the same short
prime in both factors. No restriction on the two large modulus factors. -/
def diagonalSignedNonzero (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g keep (fun d₁ d₂ n₁ n₂ =>
    if n₁=n₂ then nonzeroPairContribution M d₁ d₂ n₁ n₂ else 0)

/-- A finite uniform bound with the full original carrier and arbitrary
complex weight. The only scale input is an upper bound on mn on the bump. -/
theorem diagonalSignedNonzero_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
      (keep : ℕ → ℕ → ℕ → Prop) (M X : ℝ), 0 < M → 0 ≤ X →
      (∀ n ∈ P, 3 ≤ n) →
      (∀ n ∈ P, ∀ m ∈ dyadicCutoffNatSupport M, ((m*n : ℕ) : ℝ) ≤ X) →
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) → (∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1) →
      ‖diagonalSignedNonzero P D R S g keep M‖ ≤
        (P.card : ℝ)*R*(((dyadicCutoffNatSupport M).card : ℝ)*C*X^ε +
          M*|dyadicCutoffMass| * (1+Real.log (S : ℝ))^3) := by
  obtain ⟨C,hC,hτ⟩ := divisor_cube_uniform hε
  refine ⟨C,hC,?_⟩
  intro P D R S g keep M X hM hX hP hprod hD hg
  let K := C*X^ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let F := fun (q r s n : ℕ) => (q : ℝ)*diagonalW M (q*r) (q*s) n +
    (M*|dyadicCutoffMass|)*((q : ℝ)/((q*r).lcm (q*s) : ℝ))
  have hpos : ∀ q r s n, 0 ≤ F q r s n := by
    intro q r s n
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (diagonalW_nonneg ..)) (by positivity)
  have hnorm : ‖diagonalSignedNonzero P D R S g keep M‖ ≤
      ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, F q r s n := by
    unfold diagonalSignedNonzero commonWeightedPairSum
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro q hq
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro s hs
    by_cases hd : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s
    · rw [if_pos hd]
      have hdiag (n : ℕ) (hn : n ∈ P) :
          (∑ k ∈ P, if n=k then nonzeroPairContribution M (q*r) (q*s) n k else 0) =
            nonzeroPairContribution M (q*r) (q*s) n n := by
        rw [sum_eq_single_of_mem n hn]
        · simp only [if_true]
        · intro k _ hne
          exact if_neg (Ne.symm hne)
      simp only [← Complex.ofReal_sum]
      rw [sum_congr rfl hdiag]
      have hgs : ‖g r*star (g s)‖ ≤ 1 := by
        rw [norm_mul,norm_star]
        simpa using mul_le_mul (hg r hr) (hg s hs) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ (q : ℝ)*(∑ n ∈ P, |nonzeroPairContribution M (q*r) (q*s) n n|) :=
          mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hgs (Nat.cast_nonneg q))
            (abs_sum_le_sum_abs _ _) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := mul_sum ..
        _ ≤ _ := by
          apply sum_le_sum; intro n hn
          exact (mul_le_mul_of_nonneg_left (diagonal_nonzero_abs hM
              (hD _ hd.1).1 (hD _ hd.2.1).1 (hD _ hd.1).2 (hD _ hd.2.1).2 n)
            (Nat.cast_nonneg q)).trans_eq (by dsimp [F]; ring)
    · rw [if_neg hd,norm_zero]
      exact sum_nonneg fun n _ => hpos _ _ _ n
  rw [rotate_sum] at hnorm
  apply hnorm.trans
  calc
    _ ≤ ∑ _n ∈ P, (((dyadicCutoffNatSupport M).card : ℝ)*R*K+
        (M*|dyadicCutoffMass|)*((R : ℝ)*(1+Real.log (S : ℝ))^3)) := by
      apply sum_le_sum; intro n hn
      simp only [F,sum_add_distrib,←mul_sum]
      apply add_le_add
      · simpa only [← mul_sum] using
          (diagonalW_sum hM hK R S n (hP n hn) (hprod n hn) (fun k hk h => hτ k hk X h))
      · exact mul_le_mul_of_nonneg_left (diagonal_lcm_sum R S) (by positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,K]; ring

#print axioms diagonal_residue_divisor_bound
#print axioms diagonalSignedNonzero_le

end TwinH2.Linnik
