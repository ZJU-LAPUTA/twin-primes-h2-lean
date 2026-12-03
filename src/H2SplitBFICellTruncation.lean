import H2SplitBFIBoxSum
import H2SplitBFIFrequencyCut

/-! Uniform rapid truncation for the five physical summations, allowing
the original common-factor weight and arbitrary prime-pair restrictions. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik

theorem bfiCell_truncation_power {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ M μ Q R : ℝ, 0 < M → M ≤ μ → 0 < R →
    ∀ P U V : Finset ℕ, (P.card:ℝ) ≤ 2*Y → (U.card:ℝ) ≤ 2*Y → (V.card:ℝ) ≤ 2*Y →
    (∀ i ∈ U, 0 < i ∧ (i:ℝ)≤Q) → (∀ r ∈ V, 0 < r ∧ (r:ℝ)≤2*R) →
    ∀ W : BoxKernel, (∀ r ∈ V, ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ P, ∀ n ∈ P, ‖W r i j p n‖ ≤ 2*Y) →
    ‖bfiCellSum P U V (fun r i j p n => W r i j p n*
        ∑' h : ℤ, crtNonzeroFrequency μ (r*i) (r*j) p n h) -
      bfiCellSum P U V (fun r i j p n => W r i j p n*
        crtNonzeroTruncation μ (r*i) (r*j) p n (bfiFrequencyHeight (Y^δ) M Q R (i.gcd j)))‖
      ≤ K/Y^A := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((6+A)/δ)
  have horder : 6+A ≤ δ*(k:ℝ) := by linarith only [(div_lt_iff₀ hδ).mp hk]
  obtain ⟨C,hC,he⟩ := bfi_frequency_error k
  refine ⟨64*C*4^k,by positivity,?_⟩
  intro Y hY M μ Q R hM hμ hR P U V hP hU hV hI hR' W hW
  have hY0 := zero_lt_one.trans_le hY
  let E := (1+Y^δ/4)^k
  have hE : 0<E := by dsimp only [E]; positivity
  have hpow : Y^6*Y^A ≤ 4^k*E := by
    calc
      _ = Y^(6+A) := by rw [rpow_add hY0]; norm_num
      _ ≤ Y^(δ*(k:ℝ)) := rpow_le_rpow_of_exponent_le hY horder
      _ = (Y^δ)^k := by rw [rpow_mul hY0.le,rpow_natCast]
      _ ≤ (4*(1+Y^δ/4))^k := pow_le_pow_left₀ (rpow_nonneg hY0.le _) (by linarith) k
      _ = _ := mul_pow _ _ _
  rw [bfiCellSum_sub]
  apply (bfiCellSum_norm P U V _ (B:=2*Y*(C/E)) ?_).trans
  · calc
      _ ≤ (2*Y)*(2*Y)^2*(2*Y)^2*(2*Y*(C/E)) := by gcongr
      _ = 64*C*Y^6/E := by ring
      _ ≤ (64*C*4^k)/Y^A := by
        apply (le_div_iff₀ (rpow_pos_of_pos hY0 _)).mpr
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hE).mpr
        calc
          _ = (64*C)*(Y^6*Y^A) := by ring
          _ ≤ (64*C)*(4^k*E) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
  · intro r hr i hi j hj p hp n hn
    rw [← mul_sub,norm_mul]
    obtain ⟨hr0,hrr⟩ := hR' r hr
    obtain ⟨hi0,hiQ⟩ := hI i hi
    obtain ⟨hj0,hjQ⟩ := hI j hj
    exact mul_le_mul (hW r hr i hi j hj p hp n hn)
      (he (rpow_pos_of_pos hY0 _) hM hμ hR hr0 hi0 hj0 hrr hiQ hjQ p n)
      (norm_nonneg _) (by positivity)

end TwinH2.Linnik

#print axioms TwinH2.Linnik.bfiCell_truncation_power
