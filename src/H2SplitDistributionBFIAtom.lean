import H2BFISeparatedCRT
import H2SplitBFIOuter
import H2SplitMassRotatedParity

/-! Identify the exact CRT grid mask with the zero-extended BFI atom.
Both physical shift directions and frequency signs are included. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik

def rowSign (forward : Bool) : ℤ := if forward then 1 else -1

def signedAtomParameter (forward positiveFrequency : Bool) : ℤ :=
  -2*rowSign forward*rowSign positiveFrequency

theorem signedAtomParameter_values (forward positiveFrequency : Bool) :
    signedAtomParameter forward positiveFrequency = -2 ∨
      signedAtomParameter forward positiveFrequency = 2 := by
  cases forward <;> cases positiveFrequency <;> decide

theorem row_shift_difference {r t p d s k : ℕ} (forward : Bool)
    (hm : shiftAt forward t ⟨p,s,d,r,k⟩) :
    (d:ℤ)-p = ((r*t:ℕ):ℤ)*(rowSign forward*(k:ℤ)) := by
  cases forward
  · change p=d+r*(t*k) at hm
    rw [hm]
    simp only [rowSign,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul]
    ring
  · change d=p+r*(t*k) at hm
    rw [hm]
    simp only [rowSign,if_true,Nat.cast_add,Nat.cast_mul]
    ring

theorem reduced_gcd_eq_iff {t j s : ℕ} (ht : 0<t) :
    (t*j).gcd (t*s)=t ↔ j.Coprime s := by
  rw [Nat.gcd_mul_left]
  change t*(j.gcd s)=t ↔ j.gcd s=1
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ht (h.trans (Nat.mul_one t).symm),
    fun h => by rw [h,Nat.mul_one]⟩

private theorem inverse_phase_character {c d j : ℕ} (hc : 0<c) (hu : c.Coprime (d*j))
    (ell h : ℤ) :
    fourier h (((-2:ℝ)*(ell:ℝ)*(wPhaseInverse (d*j) c:ℝ)/(c:ℝ) : ℝ) : UnitAddCircle) =
      TwinH2.MaynardW4.phase c j ((-2:ℤ)*ell*h) d := by
  have : NeZero c := ⟨hc.ne'⟩
  obtain ⟨hd,hj⟩ := Nat.coprime_mul_iff_right.mp hu
  have hd' : IsUnit ((d:ℤ):ZMod c) := by
    simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime d c).mpr hd.symm
  have hz : ((d:ZMod c)*j)⁻¹ = (wPhaseInverse (d*j) c : ZMod c) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg (fun v : ℤ => (v:ZMod c))
      (show ((d*j:ℕ):ℤ)*wPhaseInverse (d*j) c+(c:ℤ)*(d*j).gcdB c=1 by
        simpa only [wPhaseInverse,hu.symm.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab (d*j) c).symm)
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,add_zero,Int.cast_one] using h
  rw [TwinH2.MaynardW4.phase_eq_inverse c j _ d hj hd',Int.cast_natCast,hz,
    ← Int.cast_mul,ZMod.stdAddChar_coe,fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem atom_invalid {c d j : ℕ} (hc : 0<c) (h : ¬ c.Coprime j)
    (A : ℤ) (k h₀ : ℕ) : atom A c d k (h₀,j) = 0 := by
  simp only [atom,TwinH2.MaynardW4.phase,dif_neg hc.ne',if_neg h]

/-- On a shifted row both coprimality guards in the original CRT numerator
hold for the prime multipliers. The remaining gcd test is encoded by atom itself.
No coprimality of the reduced column with the second reduced modulus is assumed. -/
theorem separated_grid_mask_eq_atom {r t s p d j k h₀ : ℕ}
    (hr : 0<r) (ht : 0<t) (hs : 0<s) (hp : 0<p) (hh₀ : 0<h₀)
    (forward positiveFrequency : Bool) (hm : shiftAt forward t ⟨p,s,d,r,k⟩)
    (hpd : p.Coprime d) (hp₁ : p.Coprime (r*(t*j))) (hd₂ : d.Coprime (r*(t*s))) :
    (if (t*j).gcd (t*s)=t ∧ crtCompatible (r*(t*j)) (r*(t*s)) p d then
      separatedInversePhase p d j ((t*s)/t) (((d:ℤ)-p)/((r*t:ℕ):ℤ))
        (rowSign positiveFrequency*(h₀:ℤ)) else 0) =
      atom (signedAtomParameter forward positiveFrequency) (p*s) d k (h₀,j) := by
  have hdif := row_shift_difference forward hm
  have hmod : Nat.ModEq (r*t) p d :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨_,hdif⟩)
  have hq : ((d:ℤ)-p)/((r*t:ℕ):ℤ)=rowSign forward*(k:ℤ) := by
    rw [hdif,Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.mul_pos hr ht).ne')]
  have hpj := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hp₁).2).2
  have hds := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hd₂).2).2
  have hcd : (p*s).Coprime d := hpd.mul_left hds.symm
  have hcs := Nat.mul_pos hp hs
  have hh : rowSign positiveFrequency*(h₀:ℤ) ≠ 0 := by
    cases positiveFrequency <;> simp [rowSign,hh₀.ne']
  by_cases hjs : j.Coprime s
  · have hg := (reduced_gcd_eq_iff ht).mpr hjs
    have hcrt : crtCompatible (r*(t*j)) (r*(t*s)) p d := by
      refine ⟨hp₁,hd₂,?_⟩
      rwa [Nat.gcd_mul_left,hg]
    have hcj : (p*s).Coprime j := hpj.mul_left hjs.symm
    rw [if_pos ⟨hg,hcrt⟩,Nat.mul_div_cancel_left s ht,hq,separatedInversePhase,if_neg hh]
    change fourier _ _ = TwinH2.MaynardW4.phase (p*s) j _ d
    rw [← Nat.cast_mul,inverse_phase_character hcs (hcd.mul_right hcj)]
    congr 1
    unfold signedAtomParameter
    ring
  · have hbad : ¬ (p*s).Coprime j := fun hh' => hjs (Nat.coprime_mul_iff_left.mp hh').2.symm
    rw [if_neg (fun h => hjs ((reduced_gcd_eq_iff ht).mp h.1)),atom_invalid hcs hbad]

private theorem split_parity_conditions (a b c d e : Prop) [Decidable a] [Decidable b]
    [Decidable c] [Decidable d] [Decidable e] {v z : ℂ} (h : (if e then v else 0)=z) :
    (if (a∧b∧c) ∧ (a∧b∧d) ∧ e then v else 0) =
      if a∧b∧d then (if c then z else 0) else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- Includes the full modulus guards on the floor rectangle. Only j's parity
belongs to the inner column, the other three parity factors are fixed on the row. -/
theorem rotated_full_grid_mask_atom :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let D := boxModuli (Y^(541/1000:ℝ))
    let P := boxPrimes (Y^u)
    ∀ r t s p d j k h₀ : ℕ, r∈Icc 1 ⌊Y^(u-1/1000)⌋₊ →
      t*j∈Icc 1 ⌊Y^(542/1000-u)⌋₊ → t*s∈Icc 1 ⌊Y^(542/1000-u)⌋₊ →
      p∈P → d∈P → p≠d → 0<h₀ → ∀ forward positiveFrequency : Bool,
      shiftAt forward t ⟨p,s,d,r,k⟩ →
      (if r*(t*j)∈D ∧ r*(t*s)∈D ∧ (t*j).gcd (t*s)=t ∧ crtCompatible (r*(t*j)) (r*(t*s)) p d
        then separatedInversePhase p d j ((t*s)/t) (((d:ℤ)-p)/((r*t:ℕ):ℤ))
          (rowSign positiveFrequency*(h₀:ℤ)) else 0) =
      (if r.Coprime 2 ∧ t.Coprime 2 ∧ s.Coprime 2 then
        (if j.Coprime 2 then atom (signedAtomParameter forward positiveFrequency) (p*s) d k (h₀,j) else 0)
        else 0) := by
  filter_upwards [fg_rotated_moduli_below_prime,eventually_ge_atTop (1:ℝ)] with Y hsep hY
  intro a b c hang
  dsimp only
  intro r t s p d j k h₀ hr h₁ h₂ hp hd hne hh forward positiveFrequency hshift
  have hY₀ := zero_lt_one.trans_le hY
  have lower (n : ℕ) {v : ℝ} (hn : n∈Icc 1 ⌊Y^v⌋₊) : 0<n ∧ (n:ℝ)≤2*Y^v := by
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    refine ⟨hn₀,((Nat.cast_le.mpr hn₁).trans (Nat.floor_le (Real.rpow_nonneg hY₀.le _))).trans ?_⟩
    linarith [Real.rpow_nonneg hY₀.le v]
  have hR := lower _ hr
  have hU := lower _ h₁
  have hV := lower _ h₂
  have ht : 0<t := Nat.pos_of_mul_pos_right hV.1
  have hs : 0<s := Nat.pos_of_mul_pos_left hV.1
  have pp := (mem_boxPrimes_data (Real.rpow_nonneg hY₀.le _) hp).1
  have dp := (mem_boxPrimes_data (Real.rpow_nonneg hY₀.le _) hd).1
  have hpd := pp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp dp).mp h))
  have sp := hsep a b c hang
  have hp₁ := ((sp p hp r hR.1 (Or.inr hR.2)).2).mul_right (sp p hp (t*j) hU.1 (Or.inl hU.2)).2
  have hd₂ := ((sp d hd r hR.1 (Or.inr hR.2)).2).mul_right (sp d hd (t*s) hV.1 (Or.inl hV.2)).2
  have he := separated_grid_mask_eq_atom hR.1 ht hs pp.pos hh forward positiveFrequency hshift hpd hp₁ hd₂
  have hA := rotated_full_product_mem hY₀ hr h₁
  have hB := rotated_full_product_mem hY₀ hr h₂
  simp only [hA,hB,Nat.coprime_mul_iff_left]
  exact split_parity_conditions (r.Coprime 2) (t.Coprime 2) (j.Coprime 2) (s.Coprime 2) _ he

#print axioms signedAtomParameter_values
#print axioms row_shift_difference
#print axioms reduced_gcd_eq_iff
#print axioms separated_grid_mask_eq_atom
#print axioms rotated_full_grid_mask_atom
end TwinH2.Linnik
