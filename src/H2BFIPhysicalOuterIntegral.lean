import H2BFISignedRowIntegral
import H2BFIOuterIntegral

/-! The actual signed CRT rows on a rotated dyadic cell give one BFI integral.
The full original modulus cutoff and the conjugated second-column weight are retained. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8

namespace TwinH2.Linnik

/-- Boundedness on the original small-axis dyadic block gives a globally
one-bounded joint coefficient, including all columns outside U. -/
theorem bfiColumnAlpha_norm_le_of_dyadic (f : ℕ → ℂ) {t : ℕ} (ht : 0<t)
    {Q : ℝ} (hQ : 0<Q) (U : Finset ℕ)
    (hU : ∀ j ∈ U, Q/2≤((t*j : ℕ) : ℝ) ∧ ‖f (t*j)‖≤1)
    (sign : ℤ) (ξ : ℝ) (h j : ℕ) : ‖bfiColumnAlpha f t Q U sign ξ h j‖≤1 := by
  apply bfiColumnAlpha_norm_le_one f ht hQ U _ sign ξ h j
  intro j hj
  obtain ⟨hscale,hf⟩ := hU j hj
  rw [Nat.cast_mul] at hscale
  refine ⟨(div_le_iff₀ (show 0<2*(t : ℝ) by positivity)).mpr ?_,hf⟩
  calc
    _ ≤ 2*((t : ℝ)*j) := by linarith
    _ = _ := by ring

theorem rotated_signed_rows_common_integral :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let D := boxModuli (Y^(541/1000 : ℝ))
    let P := boxPrimes (Y^u)
    ∀ {M μ R Q : ℝ}, 4≤M → M≤μ → μ≤2*M → 0<R → 0<Q →
    ∀ (t H J : ℕ), 0<t → ∀ (U : Finset ℕ), U ⊆ Icc 1 J →
    (∀ j ∈ U, t*j ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊) →
    ∀ (O : Finset ShiftRow) (forward positiveFrequency : Bool),
    (∀ x ∈ O, x.r ∈ Icc 1 ⌊Y^(u-1/1000)⌋₊ ∧ t*x.s ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊ ∧
      x.p ∈ P ∧ x.d ∈ P ∧ x.p≠x.d ∧ shiftAt forward t x ∧
      R≤(x.r : ℝ) ∧ Q/2≤((t*x.s : ℕ) : ℝ)) →
    ∀ f : ℕ → ℂ,
    (∑ x ∈ O, (x.r : ℂ)*star (f (t*x.s))*bfiSignedPhysicalRow D U t H μ f positiveFrequency x) =
    ((2*(t : ℝ)/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc 0 (10*M/(R*Q)),
      ∑ x ∈ O, bfiOuterWeight f t μ ξ x *
        bfiRowValue (signedAtomParameter forward positiveFrequency) H J
          (bfiColumnAlpha f t Q U (rowSign positiveFrequency) ξ) (x.p*x.s) x.d x.k := by
  filter_upwards [rotated_full_grid_mask_atom,eventually_ge_atTop (1 : ℝ)] with Y hmask hY
  intro a b c hang
  dsimp only
  intro M μ R Q hM hμ hμ' hR hQ t H J ht U hUJ hU O forward positiveFrequency hO f
  have hY' : 0≤Y := (by norm_num : (0 : ℝ)≤1).trans hY
  have hpPrime (p : ℕ) (hp : p ∈ boxPrimes (Y^(min b c))) : p.Prime :=
    (mem_boxPrimes_data (Real.rpow_nonneg hY' _) hp).1
  apply bfi_merge_row_integrals hM hμ hμ' hR hQ t (signedAtomParameter forward positiveFrequency)
    (rowSign positiveFrequency) H J U f O
  · intro x hx
    obtain ⟨_,_,hp,_,_,_,hr,hs⟩ := hO x hx
    exact ⟨(hpPrime x.p hp).pos,hr,hs⟩
  · intro x hx
    obtain ⟨hr,hs,hp,hd,hne,hshift,_,_⟩ := hO x hx
    have pp := hpPrime x.p hp
    have dp := hpPrime x.d hd
    have hpd := pp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp dp).mp h))
    apply bfiSignedPhysicalRow_integral_of_atom _ U ht (by linarith) hQ hUJ f
      forward positiveFrequency x (mem_Icc.mp hr).1
      (Nat.pos_of_mul_pos_left (mem_Icc.mp hs).1) pp.pos hpd
    intro j hj h hh
    have he := hmask a b c hang x.r t x.s x.p x.d j x.k h hr (hU j hj) hs hp hd hne
      (mem_Icc.mp hh).1 forward positiveFrequency hshift
    have sameTest (P : Prop) (a b : ℂ) (d e : Decidable P) :
        @ite ℂ P d a b = @ite ℂ P e a b := by rw [Subsingleton.elim d e]
    exact he.trans (sameTest _ _ _ _ _)

#print axioms bfiColumnAlpha_norm_le_of_dyadic
#print axioms rotated_signed_rows_common_integral

end TwinH2.Linnik

