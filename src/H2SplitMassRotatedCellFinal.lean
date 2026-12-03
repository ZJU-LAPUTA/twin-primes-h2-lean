import H2SplitMassRotatedCellBudget
import H2SplitMassRotatedFull

/-! The official H2 follows from a per-cell signed estimate on the full
modulus domain. Localization is made on positive squares before this step. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS

namespace TwinH2.Linnik

/-- A weight need only be bounded on its own dyadic cell before masking.
The subsequent restriction on the pair of moduli is arbitrary. -/
theorem rotated_weighted_cell_modes70 :
    ∃ Z : ℝ, 0 < Z ∧ ∀ᶠ Y : ℝ in atTop, ∀ u r s : ℝ,
      39/100 ≤ u → u ≤ 455/1000 → 0 ≤ r → r ≤ u-1/1000 →
      0 ≤ s → s ≤ 542/1000-u → ∀ D ⊆ boxModuli (Y^(541/1000 : ℝ)),
      ∀ j : ℕ, ∀ g : ℕ → ℂ, (∀ n ∈ commonDyadicCell ⌊Y^s⌋₊ j, ‖g n‖ ≤ 1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop, ∀ μ : ℝ, 0 < μ →
        ‖weightedCenteredZeroMode (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ (dyadicInnerWeight j g) keep μ‖ ≤
          Z*μ*Y^(2*u)/(log Y)^70 ∧
        ‖commonWeightedPairSum (boxPrimes (Y^u)) D ⌊Y^r⌋₊ ⌊Y^s⌋₊ (dyadicInnerWeight j g) keep
          (principalPairRemainder μ)‖ ≤ Y^(1+u)/(log Y)^70 := by
  obtain ⟨Z,hZ,h⟩ := rotated_zero_and_principal_log70
  refine ⟨Z,hZ,?_⟩
  filter_upwards [h] with Y hY
  intro u r s hu hU hr hru hs hsu D hD j g hg
  apply hY u r s hu hU hr hru hs hsu D hD (dyadicInnerWeight j g)
  intro n hn
  by_cases h : Nat.log2 n=j
  · simpa only [dyadicInnerWeight,if_pos h] using hg n (mem_filter.mpr ⟨hn,h⟩)
  · simp only [dyadicInnerWeight,if_neg h,norm_zero,zero_le_one]

def RotatedCellSigned70 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(542/1000-u)) g →
    ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
      dyadicCellPairNonzero (boxPrimes (Y^u)) (boxModuli (Y^(541/1000 : ℝ))) R S i j g
        (Y^(a+max b c)) ≤ C*Y^(1+u)/(log Y)^70

private theorem signed_le_same_energy (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ) (M B : ℝ)
    (h : ∀ μ ∈ ({M,2*M} : Finset ℝ),
      ‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ‖+
      ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ)‖ ≤ B) :
    pairSignedNonzeroContribution P D R S g M ≤ pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M+2*B := by
  have hh (μ : ℝ) (hμ : μ ∈ ({M,2*M} : Finset ℝ)) :
      (commonWeightedPairSum P D R S g (fun _ _ _ => True) (nonzeroPairContribution μ)).re ≤
        smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g μ+B := by
    rw [smoothWeightedBlockEnergy_three_terms]
    have hz := Complex.re_le_norm (-weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ)
    have hp := Complex.re_le_norm (-commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ))
    simp only [Complex.neg_re,norm_neg] at hz hp
    linarith only [hz,hp,h μ hμ]
  unfold pairSignedNonzeroContribution pairSmoothBlockEnergy
  exact (add_le_add (hh M (by simp)) (hh (2*M) (by simp))).trans_eq (by ring)

theorem full_signed_of_rotated_cell_signed (h : RotatedCellSigned70) : RotatedFullSignedNonzero0541 := by
  obtain ⟨A,hA,hn⟩ := h
  obtain ⟨B,hB,he⟩ := rotated_cell_energy_le_signed70
  obtain ⟨Z,hZ,hz⟩ := rotated_zero_and_principal_log62
  let κ := 1/log 2+1
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ^3*(A+B)+2*(2*Z+1),by positivity,?_⟩
  filter_upwards [hn,he,hz,eventually_ge_atTop (exp 1)] with Y hnY heY hzY hY
  intro a b c hang
  dsimp only
  intro g hg
  let u := min b c
  let w := max b c
  let r := u-1/1000
  let s := 542/1000-u
  let R := ⌊Y^r⌋₊
  let S := ⌊Y^s⌋₊
  let M := Y^(a+w)
  let P := boxPrimes (Y^u)
  let D := boxModuli (Y^(541/1000 : ℝ))
  let V := Y^(1+u)
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ)<1)).trans_le hY
  have hY₀ := zero_lt_one.trans hY1
  have hL : 1 ≤ log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have hLp : 0 < log Y := log_pos hY1
  have hV : 0 ≤ V := Real.rpow_nonneg hY₀.le _
  have hM : 0 < M := Real.rpow_pos_of_pos hY₀ _
  obtain ⟨hu,hU,_,hsum⟩ := fg_min_long_data hang
  change 39/100 ≤ u at hu
  change u ≤ 455/1000 at hU
  change a+w+u=1 at hsum
  have he' : u+a+w=1 := by linarith
  have hr : 0 ≤ r := by dsimp only [r]; linarith
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hgn : ∀ n ∈ Icc 1 S, ‖g n‖ ≤ 1 := fun n _ => hg.2 n
  have hD : D ⊆ boxModuli (Y^(541/1000 : ℝ)) := fun _ hd => hd
  have hpow : M*Y^(2*u)=V := by
    dsimp only [M,V]
    rw [← Real.rpow_add hY₀]
    congr 1
    linarith
  have hlocal (i : ℕ) (hi : i ∈ range (Nat.log2 R+1)) (j : ℕ) (hj : j ∈ range (Nat.log2 S+1)) :
      dyadicCellPairEnergy P D R S i j g M ≤ (A+B)*V/(log Y)^70 :=
    (heY u a w r s hu hU he' hr le_rfl hs le_rfl D hD g hgn i j).trans
      ((add_le_add (hnY a b c hang g hg i hi j hj) le_rfl).trans_eq (by unfold V; ring))
  have upper (e : ℝ) (he : e ≤ 1) : Y^e ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hY1.le he).trans_eq (Real.rpow_one Y)
  have hbudget := dyadic_pair_log67 hL hV (add_nonneg hA hB)
    (Real.one_le_rpow hY1.le hr) (Real.one_le_rpow hY1.le hs)
    (upper r (by dsimp only [r]; linarith)) (upper s (by dsimp only [s]; linarith)) P D g hlocal
  rw [pairSmoothBlockEnergy_floor] at hbudget
  have h67 : pairSmoothBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤ κ^3*(A+B)*V/(log Y)^62 :=
    hbudget.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hLp _)
      (pow_le_pow_right₀ hL (by norm_num : 62 ≤ 67)))
  have hsingle (μ : ℝ) (hμ : μ ∈ ({M,2*M} : Finset ℝ)) :
      ‖weightedCenteredZeroMode P D R S g (fun _ _ _ => True) μ‖+
      ‖commonWeightedPairSum P D R S g (fun _ _ _ => True) (principalPairRemainder μ)‖ ≤
      (2*Z+1)*V/(log Y)^62 := by
    have hm : 0 < μ ∧ μ ≤ 2*M := by
      simp only [mem_insert,mem_singleton] at hμ
      rcases hμ with rfl|rfl <;> constructor <;> linarith
    obtain ⟨h₀,h₁⟩ := hzY u r s hu hU hr le_rfl hs le_rfl D hD g hgn (fun _ _ _ => True) μ hm.1
    apply (add_le_add h₀ h₁).trans
    calc
      _ ≤ Z*(2*M)*Y^(2*u)/(log Y)^62+V/(log Y)^62 := by gcongr; exact hm.2
      _ = _ := by rw [show Z*(2*M)*Y^(2*u) = 2*Z*(M*Y^(2*u)) by ring,hpow]; ring
  exact (signed_le_same_energy P D R S g M _ hsingle).trans
    ((add_le_add h67 le_rfl).trans_eq (by ring))

theorem h2_of_rotated_cell_signed (h : RotatedCellSigned70) : OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_rotated_full_signed_nonzero (full_signed_of_rotated_cell_signed h)

#print axioms full_signed_of_rotated_cell_signed
#print axioms h2_of_rotated_cell_signed
#print axioms rotated_weighted_cell_modes70
end TwinH2.Linnik
