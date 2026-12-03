import H2SplitMassRotatedTruncToSite

/-! Reassemble the finite estimate, its Fourier truncation tail, and the
diagonal for both of the original smooth scales. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik

theorem h2_of_rotated_finite_off_diagonal (h : RotatedFiniteOffDiagonal) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  obtain ⟨C,hC,hfin⟩ := h
  obtain ⟨K,hK,hdiag⟩ := rotated_large_gcd_powers
  have hpay := power_gap_polynomial_log_saving (ε:=3/4000) (by norm_num) hK 0 70
  apply h2_of_rotated_cell_signed
  refine ⟨2*(C+2),by positivity,?_⟩
  filter_upwards [hfin,hdiag,hpay,rotated_off_truncation_log,eventually_ge_atTop (2:ℝ)] with
    Y hfinite hdY hpY htY hY
  intro a b c hang
  dsimp only
  intro g hg i hi j hj
  let u := min b c
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  let P := boxPrimes (Y^u)
  let D := boxModuli (Y^(541/1000:ℝ))
  let U := bfiOddCell S j
  let V := bfiOddCell R i
  let M := Y^(a+max b c)
  let budget := Y^(1+u)/(log Y)^70
  have hY1 : 1≤Y := by linarith
  have hY0 := zero_lt_one.trans_le hY1
  obtain ⟨hu,hU,_,hsum⟩ := fg_min_long_data hang
  change 39/100≤u at hu
  change u≤455/1000 at hU
  have hscale : a+max b c=1-u := by dsimp only [u]; linarith
  have hM : 0<M := rpow_pos_of_pos hY0 _
  have hR : 1≤R := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hY1 (by linarith)
  have hS : 1≤S := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hY1 (by linarith)
  have hR' : (R:ℝ)≤2*Y^(u-1/1000) :=
    (Nat.floor_le (rpow_nonneg hY0.le _)).trans (by linarith [rpow_pos_of_pos hY0 (u-1/1000)])
  have hS' : (S:ℝ)≤Y := (Nat.floor_le (rpow_nonneg hY0.le _)).trans
    ((rpow_le_rpow_of_exponent_le hY1 (show 542/1000-u≤1 by linarith)).trans_eq (rpow_one Y))
  have hD (d : ℕ) (hd : d∈D) : 0<d ∧ d.Coprime 2 :=
    ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have single (μ : ℝ) (hμ : μ∈({M,2*M}:Finset ℝ)) :
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ)).re ≤
        (C+2)*budget := by
    have hμ' : M≤μ ∧ μ≤2*M := by
      simp only [mem_insert,mem_singleton] at hμ
      rcases hμ with rfl|rfl <;> constructor <;> linarith
    have hμmax : μ≤8*Y^(1-u) := by
      have hMscale : M=Y^(1-u) := by unfold M; rw [hscale]
      rw [← hMscale]; linarith only [hμ'.2,hM]
    have hd := (hdY u μ hu hU (hM.trans_le hμ'.1) hμmax R S hR hS hR' hS' D hD g
      (fun n _ => hg.2 n) (rotatedCellKeep R i j)).1
    have hdiagRe : (diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ).re ≤ budget :=
      (Complex.re_le_norm _).trans (hd.trans (by simpa only [pow_zero,mul_one] using hpY u))
    have full (f : ℕ → ℂ) (hf : ∀ x∈U, ‖f x‖≤1) :
        (rotatedOffSeries P U V μ f).re ≤ (C+1)*budget := by
      let E := rotatedOffSeries P U V μ f
      let F := rotatedFiniteOffCell Y u M μ i j f
      have htail : ‖E-F‖≤budget := htY u hu hU M μ hM hμ'.1 i j f hf
      have hlocal := hfinite a b c hang i hi j hj f hf μ hμ
      have hF : ‖F‖≤C*budget := hlocal.trans_eq (by dsimp [budget,u]; ring)
      have htriangle : ‖E‖≤‖E-F‖+‖F‖ := by
        calc
          _ = ‖(E-F)+F‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      exact (Complex.re_le_norm _).trans ((htriangle.trans (add_le_add htail hF)).trans_eq (by ring))
    have hone := full g (fun n _ => hg.2 n)
    have hconj := full (fun n => star (g n)) (fun n _ => by simpa only [norm_star] using hg.2 n)
    have hid := rotated_cell_real_identity (u:=u) hY0 P g i j μ
    change 2*(commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ)).re =
      2*(diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ).re +
      (rotatedOffSeries P U V μ g).re + (rotatedOffSeries P U V μ (fun n => star (g n))).re at hid
    linarith only [hid,hdiagRe,hone,hconj]
  change dyadicCellPairNonzero P D R S i j g M ≤ _
  unfold dyadicCellPairNonzero
  exact (add_le_add (single M (by simp)) (single (2*M) (by simp))).trans_eq
    (by dsimp only [budget,u]; ring)

#print axioms h2_of_rotated_finite_off_diagonal
end TwinH2.Linnik
