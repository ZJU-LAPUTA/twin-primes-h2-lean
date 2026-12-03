import TwinH2IwaniecSelectedSplit
import H2HighModuliAt

/-! The minimal sieve-facing signed estimate can also omit the entire
classical range. Both directions below are unconditional implications.
The surviving high-range premise is not proved here. -/

open Filter Finset Real
open scoped BigOperators Classical
open TwinH2.CharacterBilinear

namespace TwinH2.Dispersion

def HighModulusWellFactorableBoxEstimateAt (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    ∀ w : ArithmeticFunction ℂ, WellFactorableOne (Y^θ) w →
      ‖∑ d ∈ (boxModuli (Y^θ)).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d),
        w d * primeBoxDiscrepancy Y a b c d‖ ≤ C*Y/(log Y)^30

private theorem wf_cutoff_partition {Q L : ℝ} (hLQ : L ≤ Q)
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

private theorem norm_weighted_sum_le {Q : ℝ} {w : ArithmeticFunction ℂ}
    (hw : WellFactorableOne Q w) (D : Finset ℕ) (E : ℕ → ℂ) :
    ‖∑ d ∈ D, w d * E d‖ ≤ ∑ d ∈ D, ‖E d‖ := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro d hd
  rw [norm_mul]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (hw.1.2 d) (norm_nonneg (E d))

theorem wellFactorable_of_highModulus_at {θ : ℝ} (hθ : 499/1000 ≤ θ)
    (h : HighModulusWellFactorableBoxEstimateAt θ) : WellFactorableBoxEstimateAt θ := by
  obtain ⟨C,hC,he⟩ := h
  obtain ⟨K,hK,hb⟩ := primeBoxDiscrepancy_bv
    (A := 30) (eps := 1/1000) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [he,hb,eventually_ge_atTop (1:ℝ)] with Y hhigh hlow hY
  intro a b c hang w hw
  have hhi := hhigh a b c hang w hw
  have hlo : ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
      w d * primeBoxDiscrepancy Y a b c d‖ ≤ K*Y/(log Y)^30 := by
    apply (norm_weighted_sum_le hw _ _).trans
    simpa only [show (1/2:ℝ)-1/1000=499/1000 by norm_num,Real.rpow_ofNat]
      using hlow a b c hang
  rw [← wf_cutoff_partition (Real.rpow_le_rpow_of_exponent_le hY hθ)]
  calc
    _ ≤ ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
          w d * primeBoxDiscrepancy Y a b c d‖ +
        ‖∑ d ∈ (boxModuli (Y^θ)).filter (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d),
          w d * primeBoxDiscrepancy Y a b c d‖ := norm_add_le _ _
    _ ≤ K*Y/(log Y)^30 + C*Y/(log Y)^30 := add_le_add hlo hhi
    _ = _ := by ring

theorem highModulus_of_wellFactorable_at {θ : ℝ} (hθ : 499/1000 ≤ θ)
    (h : WellFactorableBoxEstimateAt θ) : HighModulusWellFactorableBoxEstimateAt θ := by
  obtain ⟨C,hC,he⟩ := h
  obtain ⟨K,hK,hb⟩ := primeBoxDiscrepancy_bv
    (A := 30) (eps := 1/1000) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C+K,by linarith,?_⟩
  filter_upwards [he,hb,eventually_ge_atTop (1:ℝ)] with Y hfull hlow hY
  intro a b c hang w hw
  have hfu := hfull a b c hang w hw
  have hlo : ‖∑ d ∈ boxModuli (Y^(499/1000:ℝ)),
      w d * primeBoxDiscrepancy Y a b c d‖ ≤ K*Y/(log Y)^30 := by
    apply (norm_weighted_sum_le hw _ _).trans
    simpa only [show (1/2:ℝ)-1/1000=499/1000 by norm_num,Real.rpow_ofNat]
      using hlow a b c hang
  have hp := wf_cutoff_partition (Real.rpow_le_rpow_of_exponent_le hY hθ)
    (fun d => w d * primeBoxDiscrepancy Y a b c d)
  have hid : (∑ d ∈ (boxModuli (Y^θ)).filter
        (fun d => ⌊Y^(499/1000:ℝ)⌋₊ < d), w d * primeBoxDiscrepancy Y a b c d) =
      (∑ d ∈ boxModuli (Y^θ), w d * primeBoxDiscrepancy Y a b c d) -
      (∑ d ∈ boxModuli (Y^(499/1000:ℝ)), w d * primeBoxDiscrepancy Y a b c d) := by
    rw [← hp]
    ring
  rw [hid]
  exact (norm_sub_le _ _).trans ((add_le_add hfu hlo).trans_eq (by ring))

theorem highModulus_iff_wellFactorable_at {θ : ℝ} (hθ : 499/1000 ≤ θ) :
    HighModulusWellFactorableBoxEstimateAt θ ↔ WellFactorableBoxEstimateAt θ :=
  ⟨wellFactorable_of_highModulus_at hθ,highModulus_of_wellFactorable_at hθ⟩

#print axioms wellFactorable_of_highModulus_at
#print axioms highModulus_iff_wellFactorable_at

end TwinH2.Dispersion
