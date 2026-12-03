import H2SplitDistribution

/-! The translated and rescaled cutoff in the separated Fourier integral. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory Real
open scoped FourierTransform Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

def separatedCutoff (D M T ξ : ℝ) : ℂ :=
  dyadicCutoffSchwartz ((D*ξ+T)/M)

theorem separatedCutoff_continuous (D M T : ℝ) : Continuous (separatedCutoff D M T) :=
  dyadicCutoffSchwartz.continuous.comp
    (((continuous_const.mul continuous_id).add continuous_const).div_const _)

theorem norm_separatedCutoff_le (D M T ξ : ℝ) : ‖separatedCutoff D M T ξ‖ ≤ 1 := by
  simpa [separatedCutoff,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (dyadicCutoff_nonneg _)] using dyadicCutoff_le_one ((D*ξ+T)/M)

/-- The fixed bump has centre 3/2 and outer radius 1. -/
theorem separatedCutoff_tsupport_subset {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ) :
    tsupport (separatedCutoff D M T) ⊆ Icc ((M/2-T)/D) ((5*M/2-T)/D) := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  change separatedCutoff D M T ξ ≠ 0 at hξ
  have hz : (D*ξ+T)/M ∈ tsupport (dyadicBump : ℝ → ℝ) := by
    apply subset_closure
    change dyadicCutoff ((D*ξ+T)/M) ≠ 0
    intro h
    apply hξ
    simp [separatedCutoff,h]
  rw [dyadicBump.tsupport_eq] at hz
  change |(D*ξ+T)/M-3/2| ≤ 1 at hz
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hlow := (le_div_iff₀ hM).mp (show 1/2 ≤ (D*ξ+T)/M by linarith)
  have hupp := (div_le_iff₀ hM).mp (show (D*ξ+T)/M ≤ 5/2 by linarith)
  exact ⟨(div_le_iff₀ hD).mpr (by linarith), (le_div_iff₀ hD).mpr (by linarith)⟩

theorem separatedCutoff_support_length (D M T : ℝ) :
    (5*M/2-T)/D-(M/2-T)/D=2*M/D := by ring

theorem separatedCutoff_mul_integrable {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun ξ => separatedCutoff D M T ξ*g ξ) := by
  apply ((separatedCutoff_continuous D M T).mul hg).integrable_of_hasCompactSupport
  have hcompact : IsCompact (Icc ((M/2-T)/D) ((5*M/2-T)/D)) := isCompact_Icc
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  apply separatedCutoff_tsupport_subset hD hM T
  apply subset_closure
  change separatedCutoff D M T ξ ≠ 0
  intro hz
  exact hξ (by simp [hz])

#print axioms norm_separatedCutoff_le
#print axioms separatedCutoff_tsupport_subset
#print axioms separatedCutoff_support_length
#print axioms separatedCutoff_mul_integrable

end TwinH2.Linnik

