import H2SplitBFIOuterPrice
import H2SplitBFIFrequencyCut
import H2BFIPhysicalOuterIntegral

/-! The four signed sums on the actual physical CRT rows, priced before the
common divisor is summed. The frequency and column endpoints are the ones
in the untruncated prime correlation. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik

private theorem distinct_shift_primes {x : ShiftRow} {t : ℕ} {forward : Bool}
    (ht : 0<t) (hr : 0<x.r) (hk : 0<x.k) (h : shiftAt forward t x) : x.p≠x.d := by
  have hstep := Nat.mul_pos hr (Nat.mul_pos ht hk)
  cases forward
  · change x.p=x.d+x.r*(t*x.k) at h
    omega
  · change x.d=x.p+x.r*(t*x.k) at h
    omega

/-- Uniform bound for the actual signed prime-pair rows, including their
original r weight, conjugation, modulus mask, and smooth scale. -/
theorem physical_signed_rows_price (forward positiveFrequency : Bool) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let M := Y^(1-u)
    let P := boxPrimes (Y^u)
    ∀ Q R μ : ℝ, 1≤Q → Q≤2*Y^(542/1000-u) → 1≤R → R≤2*Y^(u-1/1000) →
    4≤M → M≤μ → μ≤2*M → ∀ t : ℕ, 0<t → (t:ℝ)≤Q →
    ∀ U V : Finset ℕ,
    (∀ j∈U, t*j∈Icc 1 ⌊Y^(542/1000-u)⌋₊ ∧ Q/2≤((t*j:ℕ):ℝ) ∧ ((t*j:ℕ):ℝ)≤Q) →
    (∀ r∈V, r∈Icc 1 ⌊Y^(u-1/1000)⌋₊ ∧ R≤(r:ℝ) ∧ (r:ℝ)≤2*R) →
    ∀ O : Finset ShiftRow,
    (∀ x∈O, x.r∈V ∧ x.s∈U ∧ x.p∈P ∧ x.d∈P ∧ 0<x.k ∧ shiftAt forward t x) →
    ∀ f : ℕ→ℂ, (∀ j∈U, ‖f (t*j)‖≤1) →
    ‖∑ x ∈ O, (x.r:ℂ)*star (f (t*x.s))*
       bfiSignedPhysicalRow (boxModuli (Y^(541/1000:ℝ))) U t
         (bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R t) μ f positiveFrequency x‖
      ≤ B*Y^(1+u)/((t:ℝ)*Y^(133/100000:ℝ)) := by
  have hA : signedAtomParameter forward positiveFrequency ≠ 0 := by
    rcases signedAtomParameter_values forward positiveFrequency with h | h <;> rw [h] <;> norm_num
  obtain ⟨B,hB,hprice⟩ := rotated_cell_integral _ hA
  refine ⟨B,hB,?_⟩
  filter_upwards [hprice,rotated_signed_rows_common_integral] with Y he hid
  intro a b c hang
  dsimp only
  intro Q R μ hQ hQa hR hRa hM hμ hμ' t ht htQ U V hU hV O hO f hf
  let u := min b c
  let M := Y^(1-u)
  let H := bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R t
  let J := ⌊2*(Q/(t:ℝ))⌋₊
  have ht0 : 0<(t:ℝ) := by exact_mod_cast ht
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have hsmall (j : ℕ) (hj : j∈U) : 0<j ∧ (j:ℝ)≤Q/t := by
    obtain ⟨hm,_,hu⟩ := hU j hj
    rw [Nat.cast_mul] at hu
    exact ⟨Nat.pos_of_mul_pos_left (mem_Icc.mp hm).1,
      (le_div_iff₀ ht0).mpr ((mul_comm (j:ℝ) (t:ℝ)).le.trans hu)⟩
  have hUJ : U ⊆ Icc 1 J := by
    intro j hj
    obtain ⟨h0,hu⟩ := hsmall j hj
    exact mem_Icc.mpr ⟨h0,Nat.le_floor (show (j:ℝ)≤2*(Q/t) by linarith [div_pos hQ0 ht0])⟩
  have hIntegral := hid a b c hang hM hμ hμ' hR0 hQ0 t H J ht U hUJ
    (fun j hj => (hU j hj).1) O forward positiveFrequency (fun x hx => by
      obtain ⟨hr,hs,hp,hd,hk,hshift⟩ := hO x hx
      exact ⟨(hV _ hr).1,(hU _ hs).1,hp,hd,
        distinct_shift_primes ht (mem_Icc.mp (hV _ hr).1).1 hk hshift,hshift,
        (hV _ hr).2.1,(hU _ hs).2.1⟩) f
  have hbound := he a b c hang Q R hQ hQa hR hRa t ht htQ U V hsmall
    (fun r hr => (hV r hr).2) O forward (fun x hx => by
      obtain ⟨hr,hs,hp,hd,hk,hshift⟩ := hO x hx
      exact ⟨hp,hd,hs,hr,hk,hshift⟩)
    (bfiOuterWeight f t μ) (bfiColumnAlpha f t Q U (rowSign positiveFrequency))
    (fun ξ x hx => (bfiOuterWeight_norm_le f t μ ξ x (hf x.s (hO x hx).2.1)).trans
      (hV x.r (hO x hx).1).2.2)
    (fun ξ h j => bfiColumnAlpha_norm_le_of_dyadic f ht hQ0 U
      (fun k hk => ⟨(hU k hk).2.1,hf k hk⟩) _ ξ h j)
  rw [hIntegral]
  simpa only [Complex.real_smul,H,J,M,u,bfiFrequencyHeight] using hbound

end TwinH2.Linnik

#print axioms TwinH2.Linnik.physical_signed_rows_price

