import H2BFISeparatedCRT
import H2BFISeparatedGrid

/-! The original finite CRT sum on a full-gcd class, integrated over one real interval. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem separatedD_eq_mul {r t s : ℕ} (hts : t ∣ s) :
    separatedD r t s = (r : ℝ)*s := by
  unfold separatedD
  rw [← Nat.cast_mul,Nat.mul_assoc,Nat.mul_div_cancel' hts,Nat.cast_mul]

/-- One real interval works simultaneously for all rows with D at least D₀.
For positive n the real shift 2/n is at most 2. -/
theorem separatedCutoff_CRT_common_support {r t s n : ℕ} (hts : t ∣ s) (hn : 0<n)
    {D₀ M : ℝ} (hD₀ : 0<D₀) (hDs : D₀≤(r : ℝ)*s) (hM : 4≤M) :
    tsupport (separatedCutoff (separatedD r t s) M (2/(n : ℝ))) ⊆
      Set.Icc 0 ((5*M/2)/D₀) := by
  rw [← separatedD_eq_mul (r := r) hts] at hDs
  have hD := hD₀.trans_le hDs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : 2/(n : ℝ) ≤ M/2 := (div_le_self (by norm_num) hn').trans (by linarith)
  intro ξ hξ
  obtain ⟨hl,hu⟩ := separatedCutoff_tsupport_subset hD (by linarith) _ hξ
  refine ⟨(div_nonneg (sub_nonneg.mpr hT) hD.le).trans hl,hu.trans ?_⟩
  exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hD.le).trans
    (div_le_div_of_nonneg_left (by positivity) hD₀ hDs)

theorem separatedCutoff_integral_Icc {D M : ℝ} (hD : 0<D) (hM : 0<M)
    (T : ℝ) (G : ℝ → ℂ) :
    (∫ ξ : ℝ, separatedCutoff D M T ξ * G ξ) =
    ∫ ξ in Set.Icc ((M/2-T)/D) ((5*M/2-T)/D), separatedCutoff D M T ξ * G ξ := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hx : ξ ∈ Set.Icc ((M/2-T)/D) ((5*M/2-T)/D)
  · simp [hx]
  have hz : separatedCutoff D M T ξ=0 := by
    by_contra hn
    exact hx (separatedCutoff_tsupport_subset hD hM T (subset_closure hn))
  simp [hx,hz]

/-- For each fixed outer row the frequency window can vary with the column.
All cutoffs outside the fixed real interval vanish. -/
theorem crtNonzeroFrequency_separated_sum {r t s n₁ n₂ : ℕ} (hr : 0<r) (ht : 0<t)
    (hs : 0<s) (hn₁ : 0<n₁) (hn : n₁.Coprime n₂) {M Q : ℝ} (hM : 0<M) (hQ : 0<Q)
    (f : ℕ → ℂ) (J : Finset ℕ) (H : ℕ → Finset ℤ) (hj : ∀ j ∈ J, 0<j)
    (hg : ∀ j ∈ J, (t*j).gcd s=t)
    (hc : ∀ j ∈ J, crtCompatible (r*(t*j)) (r*s) n₁ n₂) :
    let D := separatedD r t s
    let T := 2/(n₁ : ℝ)
    let ell := ((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)
    (∑ j ∈ J, ∑ h ∈ H j, f (t*j)*crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc ((M/2-T)/D) ((5*M/2-T)/D),
      separatedCutoff D M T ξ * (∑ j ∈ J, ∑ h ∈ H j,
        separatedAlpha f t Q ξ h j * separatedInversePhase n₁ n₂ j (s/t) ell h) := by
  dsimp only
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀,hj₀⟩ := hJ
    have hdiv : t ∣ s := hg j₀ hj₀ ▸ Nat.gcd_dvd_right (t*j₀) s
    have hv : 0<s/t := Nat.div_pos (Nat.le_of_dvd hs hdiv) ht
    have hD : 0<separatedD r t s := mul_pos (by exact_mod_cast Nat.mul_pos hr ht)
      (by exact_mod_cast hv)
    let T := 2/(n₁ : ℝ)
    let ρ (j : ℕ) := separatedInversePhase n₁ n₂ j (s/t) (((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ))
    rw [← separatedCutoff_integral_Icc hD hM,← separated_weighted_grid f t hD hM hQ T J H hj ρ]
    apply sum_congr rfl
    intro j hj'
    apply sum_congr rfl
    intro h _
    rw [crtNonzeroFrequency_separated_row hr ht (hj j hj') hs hn₁ hn (hg j hj') (hc j hj') hM]
    dsimp only [ρ,T]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    simp

/-- The carrier J can be the very same finite set for every outer row.
The full gcd class is selected on the original CRT side, while incompatibility
and the gcd test are both extended by zero in the arithmetic character. -/
theorem crtNonzeroFrequency_separated_full_grid {r t s n₁ n₂ : ℕ}
    (hr : 0<r) (ht : 0<t) (hs : 0<s) (hn₁ : 0<n₁) (hn : n₁.Coprime n₂)
    {M Q : ℝ} (hM : 0<M) (hQ : 0<Q) (f : ℕ → ℂ)
    (J : Finset ℕ) (H : ℕ → Finset ℤ) (hj : ∀ j ∈ J, 0<j) :
    let D := separatedD r t s
    let T := 2/(n₁ : ℝ)
    let ell := ((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)
    (∑ j ∈ J, if (t*j).gcd s=t then
      ∑ h ∈ H j, f (t*j)*crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h else 0) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc ((M/2-T)/D) ((5*M/2-T)/D),
      separatedCutoff D M T ξ * (∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j *
        (if (t*j).gcd s=t ∧ crtCompatible (r*(t*j)) (r*s) n₁ n₂
          then separatedInversePhase n₁ n₂ j (s/t) ell h else 0)) := by
  classical
  let P (j : ℕ) := (t*j).gcd s=t ∧ crtCompatible (r*(t*j)) (r*s) n₁ n₂
  let J' := J.filter P
  let ρ (j : ℕ) := separatedInversePhase n₁ n₂ j (s/t) (((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ))
  have he := crtNonzeroFrequency_separated_sum hr ht hs hn₁ hn hM hQ f J' H
    (fun j h => hj j (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  calc
    _ = ∑ j ∈ J', ∑ h ∈ H j, f (t*j)*crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h := by
      rw [show J'=J.filter P from rfl,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hg : (t*j).gcd s=t
      · by_cases hc : crtCompatible (r*(t*j)) (r*s) n₁ n₂
        · simp [hg,hc]
        · simp [hg,hc,crtNonzeroFrequency]
      · simp [hg]
    _ = _ := by
      rw [he]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro ξ _
      apply congrArg (fun z : ℂ => separatedCutoff (separatedD r t s) M (2/(n₁ : ℝ)) ξ*z)
      change (∑ j ∈ J.filter P, ∑ h ∈ H j, separatedAlpha f t Q ξ h j*ρ j h) =
        ∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j*(if P j then ρ j h else 0)
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      change (if P j then ∑ h ∈ H j, separatedAlpha f t Q ξ h j*ρ j h else 0) =
        ∑ h ∈ H j, separatedAlpha f t Q ξ h j*(if P j then ρ j h else 0)
      by_cases hp : P j
      · rw [if_pos hp]
        exact sum_congr rfl (fun h _ => by rw [if_pos hp])
      · rw [if_neg hp]
        exact (sum_eq_zero (fun h _ => by rw [if_neg hp,mul_zero])).symm

#print axioms separatedD_eq_mul
#print axioms separatedCutoff_CRT_common_support
#print axioms separatedCutoff_integral_Icc
#print axioms crtNonzeroFrequency_separated_sum
#print axioms crtNonzeroFrequency_separated_full_grid

end TwinH2.Linnik

