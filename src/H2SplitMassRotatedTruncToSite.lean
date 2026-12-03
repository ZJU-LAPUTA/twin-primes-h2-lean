import H2SplitMassRotatedCellFinal
import H2SplitBFIOddCells
import H2SplitBFICellTruncation
import H2SplitDistributionRotatedGcd

/-! Finite complex off-diagonal sums on the original odd dyadic cells. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS

namespace TwinH2.Linnik

def rotatedOffWeight (g : ℕ → ℂ) : BoxKernel := fun r x y p n =>
  if p ≠ n then (r : ℂ)*(g x*star (g y)) else 0

def rotatedFiniteOffCell (Y u M μ : ℝ) (i j : ℕ) (g : ℕ → ℂ) : ℂ :=
  let P := boxPrimes (Y^u)
  let U := bfiOddCell ⌊Y^(542/1000-u)⌋₊ j
  let V := bfiOddCell ⌊Y^(u-1/1000)⌋₊ i
  let Q := 2*(2:ℝ)^j
  let R := (2:ℝ)^i
  bfiCellSum P U V (fun r x y p n => rotatedOffWeight g r x y p n *
    crtNonzeroTruncation μ (r*x) (r*y) p n
      (bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R (x.gcd y)))

def RotatedFiniteOffDiagonal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    let M := Y^(a+max b c)
    ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
    ∀ g : ℕ → ℂ, (∀ x ∈ bfiOddCell S j, ‖g x‖ ≤ 1) →
    ∀ μ ∈ ({M,2*M} : Finset ℝ),
      ‖rotatedFiniteOffCell Y u M μ i j g‖ ≤ C*Y^(1+u)/(log Y)^70

def rotatedOffSeries (P U V : Finset ℕ) (μ : ℝ) (f : ℕ → ℂ) : ℂ :=
  bfiCellSum P U V (fun r x y p n => rotatedOffWeight f r x y p n *
    ∑' h : ℤ, crtNonzeroFrequency μ (r*x) (r*y) p n h)

/-- The real projection of a Fourier sum uses both the original coefficient
and its conjugate. The diagonal stays in its original real-valued operator. -/
theorem rotated_cell_real_identity {Y u : ℝ} (hY : 0<Y) (P : Finset ℕ)
    (g : ℕ → ℂ) (i j : ℕ) (μ : ℝ) :
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    let D := boxModuli (Y^(541/1000:ℝ))
    let U := bfiOddCell S j
    let V := bfiOddCell R i
    2*(commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ)).re =
      2*(diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ).re +
      (rotatedOffSeries P U V μ g).re + (rotatedOffSeries P U V μ (fun n => star (g n))).re := by
  dsimp only
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  let D := boxModuli (Y^(541/1000:ℝ))
  let U := bfiOddCell S j
  let V := bfiOddCell R i
  let Z : BoxKernel := fun r x y p n => ∑' h : ℤ, crtNonzeroFrequency μ (r*x) (r*y) p n h
  let F := fun d e p n => if p ≠ n then nonzeroPairContribution μ d e p n else 0
  let E := fun d e p n => if p = n then nonzeroPairContribution μ d e p n else 0
  have hsplit : commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ) =
      diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ +
        commonWeightedPairSum P D R S g (rotatedCellKeep R i j) F := by
    change _ = commonWeightedPairSum P D R S g _ E + _
    rw [← commonWeightedPairSum_add]
    apply congrArg (commonWeightedPairSum P D R S g _)
    funext d e p n
    by_cases h : p=n <;> simp [E,F,h]
  have hbox : commonWeightedPairSum P D R S g (rotatedCellKeep R i j) F =
      bfiCellSum P U V (fun r x y p n => rotatedOffWeight g r x y p n*((Z r x y p n).re:ℂ)) := by
    rw [rotated_cell_eq_odd_box hY P g i j F]
    apply congrArg (bfiCellSum P U V)
    funext r x y p n
    by_cases h : p=n <;> simp [rotatedOffWeight,Z,F,nonzeroPairContribution,h]
  have hstar (r x y p n : ℕ) : star (rotatedOffWeight g r x y p n) =
      rotatedOffWeight (fun m => star (g m)) r x y p n := by
    by_cases h : p=n <;> simp [rotatedOffWeight,h,mul_comm,mul_left_comm,mul_assoc]
  have hproj := bfiCell_real_projection P U V (rotatedOffWeight g) Z
  simp only [hstar] at hproj
  change 2*(commonWeightedPairSum P D R S g _ _).re = _
  rw [hsplit,Complex.add_re,hbox,mul_add,hproj]
  exact (add_assoc _ _ _).symm

private theorem odd_card (B j : ℕ) : (bfiOddCell B j).card ≤ B := by
  have h := card_le_card (filter_subset (fun n : ℕ => n.Coprime 2 ∧ Nat.log2 n=j) (Icc 1 B))
  simpa [bfiOddCell,Nat.card_Icc] using h

/-- The cost of restoring the infinite sum is uniform in the original cell
indices, both smooth scales and all one-bounded complex coefficients. -/
theorem rotated_off_truncation_log :
    ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
    ∀ M μ : ℝ, 0<M → M≤μ → ∀ i j : ℕ, ∀ f : ℕ → ℂ,
    let S := ⌊Y^(542/1000-u)⌋₊
    let R := ⌊Y^(u-1/1000)⌋₊
    let U := bfiOddCell S j
    let V := bfiOddCell R i
    (∀ x∈U, ‖f x‖≤1) →
      ‖rotatedOffSeries (boxPrimes (Y^u)) U V μ f - rotatedFiniteOffCell Y u M μ i j f‖ ≤
        Y^(1+u)/(log Y)^70 := by
  obtain ⟨K,hK,hcut⟩ := bfiCell_truncation_power (δ:=1/100000) (by norm_num) 0
  have hpay := power_gap_polynomial_log_saving (ε:=1) (by norm_num) hK 0 70
  filter_upwards [hpay,eventually_ge_atTop (1:ℝ)] with Y hy hY
  intro u hu hU M μ hM hμ i j f
  dsimp only
  intro hf
  let S := ⌊Y^(542/1000-u)⌋₊
  let R := ⌊Y^(u-1/1000)⌋₊
  let U := bfiOddCell S j
  let V := bfiOddCell R i
  let P := boxPrimes (Y^u)
  have hY0 := zero_lt_one.trans_le hY
  have upper (e : ℝ) (he : e≤1) : Y^e≤Y :=
    (rpow_le_rpow_of_exponent_le hY he).trans_eq (rpow_one _)
  have floor_upper (e : ℝ) (he : e≤1) : (⌊Y^e⌋₊:ℝ)≤Y :=
    (Nat.floor_le (rpow_nonneg hY0.le _)).trans (upper _ he)
  have hS : (S:ℝ)≤Y := floor_upper _ (by linarith)
  have hR : (R:ℝ)≤Y := floor_upper _ (by linarith)
  have hUcard : (U.card:ℝ)≤2*Y := by
    have h : (U.card:ℝ)≤S := by exact_mod_cast odd_card S j
    linarith
  have hVcard : (V.card:ℝ)≤2*Y := by
    have h : (V.card:ℝ)≤R := by exact_mod_cast odd_card R i
    linarith
  have hPcard : (P.card:ℝ)≤2*Y :=
    (boxPrimes_card_le_twice (rpow_nonneg hY0.le u)).trans (by linarith [upper u (by linarith)])
  have hbounded (r : ℕ) (hr : r∈V) (x : ℕ) (hx : x∈U) (y : ℕ) (hy : y∈U)
      (p n : ℕ) : ‖rotatedOffWeight f r x y p n‖≤2*Y := by
    have hr' : (r:ℝ)≤R := by exact_mod_cast (bfiOddCell_spec hr).2.1
    by_cases h : p=n
    · simp only [rotatedOffWeight,h,ne_self_iff_false,if_false,norm_zero]
      positivity
    · simp only [rotatedOffWeight,if_pos h,norm_mul,norm_star,Complex.norm_natCast]
      calc
        _ ≤ (r:ℝ)*(1*1) := by gcongr <;> apply hf <;> assumption
        _ ≤ _ := by linarith
  have hc := hcut Y hY M μ (2*(2:ℝ)^j) ((2:ℝ)^i) hM hμ (by positivity)
    P U V hPcard hUcard hVcard (fun x hx => ⟨(bfiOddCell_spec hx).1,by
      exact_mod_cast (bfiOddCell_spec hx).2.2.2.1.le⟩) (fun r hr => ⟨(bfiOddCell_spec hr).1,by
      exact_mod_cast (bfiOddCell_spec hr).2.2.2.1.le⟩) (rotatedOffWeight f)
    (fun r hr x hx y hy p _ n _ => hbounded r hr x hx y hy p n)
  have hKy : K≤K*Y^u := le_mul_of_one_le_right hK (one_le_rpow hY (by linarith))
  have hb := hy u
  rw [show 1+u-1=u by ring,pow_zero,mul_one] at hb
  exact hc.trans (by simpa using hKy.trans hb)

#print axioms rotated_cell_real_identity
#print axioms rotated_off_truncation_log
end TwinH2.Linnik
