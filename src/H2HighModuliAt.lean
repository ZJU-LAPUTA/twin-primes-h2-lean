import H2PBoxWeighted
import H2LevelAt

/-! Only the high-modulus part of the fixed split remains analytic.
The entire range d <= Y^(499/1000) is proved here from ordinary BV,
including the divisor weight created by all repeated factorizations. -/

open Filter Finset Real
open scoped BigOperators Classical
open TwinH2.CharacterBilinear

namespace TwinH2.Dispersion

/-- The sole new distribution interface keeps only the moduli beyond the
unconditionally settled classical range. -/
def HighModulusFixedSplitBoxEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let Q := Y^θ
    let R := Y^(ipSmallExponent a)
    let S := Y^(ipLargeExponentAt θ a)
    ∀ f g : ArithmeticFunction ℂ, OrderOneAt R f → OrderOneAt S g →
      ‖∑ d ∈ (boxModuli Q).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d),
        (f*g) d * primeBoxDiscrepancy Y a b c d‖ ≤ C*Y/(log Y)^30

private theorem boxModuli_cutoff_partition {Q L : ℝ} (hLQ : L ≤ Q)
    (F : ℕ → ℂ) :
    (∑ d ∈ boxModuli L, F d) +
      (∑ d ∈ (boxModuli Q).filter (fun d => ⌊L⌋₊ < d), F d) =
        ∑ d ∈ boxModuli Q, F d := by
  have hfloor : ⌊L⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_mono hLQ
  have hfilter : (boxModuli Q).filter (fun d => d ≤ ⌊L⌋₊) = boxModuli L := by
    ext d
    simp only [boxModuli,mem_filter,mem_Icc]
    constructor
    · intro h
      exact ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩
    · intro h
      exact ⟨⟨⟨h.1.1,h.1.2.trans hfloor⟩,h.2⟩,h.1.2⟩
  rw [← hfilter]
  simp only [sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases h : d ≤ ⌊L⌋₊
  · have hn : ¬ ⌊L⌋₊ < d := by omega
    simp [h,hn]
  · have hn : ⌊L⌋₊ < d := by omega
    simp [h,hn]

private theorem cutoff_le_level {Y θ : ℝ} (hY : 1 ≤ Y) (hθ : 499/1000 ≤ θ) :
    Y^(499/1000:ℝ) ≤ Y^θ :=
  Real.rpow_le_rpow_of_exponent_le hY hθ

/-- This direction makes the high-modulus input sufficient for the exact
original FixedSplitBoxEstimate. -/
theorem fixedSplit_of_highModulus_at {θ : ℝ} (hθ : 499/1000 ≤ θ)
    (h : HighModulusFixedSplitBoxEstimateAt θ) : FixedSplitBoxEstimateAt θ := by
  obtain ⟨C,hC,he⟩ := h
  obtain ⟨K,hK,hb⟩ := primeBoxDiscrepancy_tau_bv
    (A := 30) (eps := 1/1000) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [he,hb,eventually_ge_atTop (1:ℝ)] with Y hhigh hlow hY
  intro a b c hang
  dsimp only
  intro f g hf hg
  have hhi := hhigh a b c hang f g hf hg
  have hlo : ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
      (f*g) d * primeBoxDiscrepancy Y a b c d‖ ≤ K*Y/(log Y)^30 := by
    apply (convolution_error_norm_le_tau _ _ hf hg).trans
    simpa only [show (1/2:ℝ)-1/1000=499/1000 by norm_num,Real.rpow_ofNat]
      using hlow a b c hang
  rw [← convolution_rectangle _ _ _ hf hg]
  rw [← boxModuli_cutoff_partition (cutoff_le_level hY hθ)]
  calc
    _ ≤ ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
          (f*g) d*primeBoxDiscrepancy Y a b c d‖ +
        ‖∑ d ∈ (boxModuli (Y^θ)).filter
          (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d),
          (f*g) d*primeBoxDiscrepancy Y a b c d‖ := norm_add_le _ _
    _ ≤ K*Y/(log Y)^30 + C*Y/(log Y)^30 := add_le_add hlo hhi
    _ = _ := by ring

/-- Conversely, deleting the already controlled low range does not add a
new mathematical requirement. -/
theorem highModulus_of_fixedSplit_at {θ : ℝ} (hθ : 499/1000 ≤ θ)
    (h : FixedSplitBoxEstimateAt θ) : HighModulusFixedSplitBoxEstimateAt θ := by
  obtain ⟨C,hC,he⟩ := h
  obtain ⟨K,hK,hb⟩ := primeBoxDiscrepancy_tau_bv
    (A := 30) (eps := 1/1000) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [he,hb,eventually_ge_atTop (1:ℝ)] with Y hfull hlow hY
  intro a b c hang
  dsimp only
  intro f g hf hg
  have hfu := hfull a b c hang f g hf hg
  rw [← convolution_rectangle _ _ _ hf hg] at hfu
  have hlo : ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
      (f*g) d * primeBoxDiscrepancy Y a b c d‖ ≤ K*Y/(log Y)^30 := by
    apply (convolution_error_norm_le_tau _ _ hf hg).trans
    simpa only [show (1/2:ℝ)-1/1000=499/1000 by norm_num,Real.rpow_ofNat]
      using hlow a b c hang
  have hp := boxModuli_cutoff_partition (cutoff_le_level hY hθ)
    (fun d => (f*g) d * primeBoxDiscrepancy Y a b c d)
  have hid : (∑ d ∈ (boxModuli (Y^θ)).filter
        (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d),
        (f*g) d * primeBoxDiscrepancy Y a b c d) =
      (∑ d ∈ boxModuli (Y^θ),
        (f*g) d * primeBoxDiscrepancy Y a b c d) -
      (∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
        (f*g) d * primeBoxDiscrepancy Y a b c d) := by
    rw [← hp]
    ring
  rw [hid]
  calc
    _ ≤ ‖∑ d ∈ boxModuli (Y^θ),
          (f*g) d*primeBoxDiscrepancy Y a b c d‖ +
        ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
          (f*g) d*primeBoxDiscrepancy Y a b c d‖ := norm_sub_le _ _
    _ ≤ C*Y/(log Y)^30 + K*Y/(log Y)^30 := add_le_add hfu hlo
    _ = _ := by ring

theorem highModulus_iff_fixedSplit_at {θ : ℝ} (hθ : 499/1000 ≤ θ) :
    HighModulusFixedSplitBoxEstimateAt θ ↔ FixedSplitBoxEstimateAt θ :=
  ⟨fixedSplit_of_highModulus_at hθ,highModulus_of_fixedSplit_at hθ⟩

#print axioms fixedSplit_of_highModulus_at
#print axioms highModulus_iff_fixedSplit_at

end TwinH2.Dispersion
