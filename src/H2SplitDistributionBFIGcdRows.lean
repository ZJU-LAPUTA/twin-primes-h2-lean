import H2SplitDistributionBFIAtom
import H2SplitDistributionBFIReindex
import H2SplitBFIBoxSum

/-! At fixed t the entire fivefold complex cell, including both modulus
axes, is exactly a sum over the physical ShiftRows and one reduced column. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik

def reducedGcdAxis (t : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (U.filter (t ∣ ·)).image (·/t)

theorem mem_reducedGcdAxis {t j : ℕ} (ht : 0<t) (U : Finset ℕ) :
    j∈reducedGcdAxis t U ↔ t*j∈U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨t*j,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left j ht⟩

theorem reducedGcdAxis_subset_Icc_div {t S : ℕ} (ht : 0<t) {U : Finset ℕ}
    (hU : U⊆Icc 1 S) : reducedGcdAxis t U ⊆ Icc 1 (S/t) := by
  intro j hj
  obtain ⟨hl,hh⟩ := mem_Icc.mp (hU ((mem_reducedGcdAxis ht U).mp hj))
  exact mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,(Nat.le_div_iff_mul_le ht).mpr
    ((Nat.mul_comm j t).le.trans hh)⟩

/-- The actual nonzero quotient keeps the reciprocal common-modulus factor
in its upper endpoint on every dyadic block. -/
theorem physical_shift_rows_k_le (forward : Bool) {t R B : ℕ} (ht : 0<t) (hR : 0<R)
    (V U P : Finset ℕ) (hV : ∀ r∈V, R≤r)
    (hspan : ∀ p∈P, ∀ d∈P, p≤d+B) {x : ShiftRow}
    (hx : x∈physicalShiftRows forward t V U P) : x.k≤B/(R*t) := by
  obtain ⟨hr,_,hp,hd,_,hshift⟩ := physical_shift_rows_spec forward t ht V U P
    (fun r hr => hR.trans_le (hV r hr)) hx
  have hdiff : x.r*(t*x.k)≤B := by
    cases forward
    · change x.p=x.d+x.r*(t*x.k) at hshift
      have hh := hspan _ hp _ hd
      omega
    · change x.d=x.p+x.r*(t*x.k) at hshift
      have hh := hspan _ hd _ hp
      omega
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hR ht)).mpr
  calc
    x.k*(R*t) = R*(t*x.k) := by ring
    _ ≤ x.r*(t*x.k) := Nat.mul_le_mul_right _ (hV _ hr)
    _ ≤ B := hdiff

private theorem sum_divisible_to_axis (t : ℕ) (_ht : 0<t) (U : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ U, if t∣i then f i else 0) = ∑ j ∈ reducedGcdAxis t U, f (t*j) := by
  let T := U.filter (t∣·)
  have hinj : Set.InjOn (fun i : ℕ => i/t) T := by
    intro i hi b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (t*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  unfold reducedGcdAxis
  rw [sum_image hinj,← sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]

theorem sum_gcd_fiber_to_axes (t : ℕ) (ht : 0<t) (U : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then F i b else 0) =
    ∑ j ∈ reducedGcdAxis t U, ∑ s ∈ reducedGcdAxis t U,
      if j.Coprime s then F (t*j) (t*s) else 0 := by
  calc
    _ = ∑ i ∈ U, if t∣i then
        ∑ b ∈ U, if t∣b then (if i.gcd b=t then F i b else 0) else 0 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : t∣i
      · rw [if_pos hi]
        apply sum_congr rfl
        intro b _
        by_cases hb : t∣b
        · rw [if_pos hb]
        · have hne : i.gcd b ≠ t := fun he => hb (he ▸ Nat.gcd_dvd_right i b)
          rw [if_neg hb,if_neg hne]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro b _
        have hne : i.gcd b ≠ t := fun he => hi (he ▸ Nat.gcd_dvd_left i b)
        rw [if_neg hne]
    _ = _ := by
      simp_rw [sum_divisible_to_axis t ht U,reduced_gcd_eq_iff ht]

private theorem move_column (U P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ j ∈ U, ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P, F j s p d) =
    ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P, ∑ j ∈ U, F j s p d := by
  calc
    _ = ∑ s ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ d ∈ P, F j s p d := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      calc
        _ = ∑ p ∈ P, ∑ j ∈ U, ∑ d ∈ P, F j s p d := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => sum_comm)

/-- Exact equality for every original complex coefficient and both modulus
axes. The common divisor, shift direction, and shift congruence are explicit. -/
theorem bfiCellSum_gcd_shift_reindex (P U V : Finset ℕ) (t : ℕ) (ht : 0<t)
    (forward : Bool) (F : BoxKernel) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ physicalShiftGuard forward t r p d then F r i b p d else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
      ∑ j ∈ reducedGcdAxis t U, if j.Coprime x.s then F x.r (t*j) (t*x.s) x.p x.d else 0 := by
  let T := reducedGcdAxis t U
  let G := physicalShiftGuard forward t
  unfold bfiCellSum
  calc
    _ = ∑ r ∈ V, ∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then
          ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r i b p d else 0 else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro b _
      by_cases he : i.gcd b=t <;> simp [he,G]
    _ = ∑ r ∈ V, ∑ j ∈ T, ∑ s ∈ T, if j.Coprime s then
          ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r (t*j) (t*s) p d else 0 else 0 :=
      sum_congr rfl (fun r _ => sum_gcd_fiber_to_axes t ht U (fun i b =>
        ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r i b p d else 0))
    _ = ∑ r ∈ V, ∑ j ∈ T, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, if G r p d then
          (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro s _
      by_cases he : j.Coprime s
      · simp only [if_pos he]
      · simp only [if_neg he,ite_self,sum_const_zero]
    _ = ∑ r ∈ V, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, ∑ j ∈ T, if G r p d then
          (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0 :=
      sum_congr rfl (fun r _ => move_column T P (fun j s p d =>
        if G r p d then (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0))
    _ = ∑ r ∈ V, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, if G r p d then
          ∑ j ∈ T, if j.Coprime s then F r (t*j) (t*s) p d else 0 else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro d _
      by_cases h : G r p d <;> simp [h]
    _ = _ := physical_shift_sum_reindex forward t V T P (fun x =>
      ∑ j ∈ T, if j.Coprime x.s then F x.r (t*j) (t*x.s) x.p x.d else 0)

/-- The true signed CRT frequencies already vanish outside the shift
congruence. This version starts only with the original gcd and ordering tests. -/
theorem bfiCellSum_signed_crt_shift_rows (P U V : Finset ℕ) (t H : ℕ)
    (ht : 0<t) (forward positiveFrequency : Bool) (M : ℝ) (W : BoxKernel) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ (if forward then p<d else d<p) then
        W r i b p d * ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (r*i) (r*b) p d
          (rowSign positiveFrequency*(h:ℤ)) else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P, ∑ j ∈ reducedGcdAxis t U,
      if (t*j).gcd (t*x.s)=t then W x.r (t*j) (t*x.s) x.p x.d *
        ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (x.r*(t*j)) (x.r*(t*x.s)) x.p x.d
          (rowSign positiveFrequency*(h:ℤ)) else 0 := by
  let F : BoxKernel := fun r i b p d => W r i b p d * ∑ h ∈ Icc 1 H,
    crtNonzeroFrequency M (r*i) (r*b) p d (rowSign positiveFrequency*(h:ℤ))
  calc
    _ = bfiCellSum P U V (fun r i b p d =>
        if i.gcd b=t ∧ physicalShiftGuard forward t r p d then F r i b p d else 0) := by
      apply congrArg (bfiCellSum P U V)
      funext r i b p d
      by_cases hg : i.gcd b=t
      · by_cases hm : Nat.ModEq (r*t) p d
        · simp [F,hg,physicalShiftGuard,hm]
        · have hz : ¬ crtCompatible (r*i) (r*b) p d := fun h => hm (by
            simpa only [Nat.gcd_mul_left,hg] using h.2.2)
          simp [F,hg,physicalShiftGuard,hm,crtNonzeroFrequency,hz]
      · simp [hg]
    _ = _ := by
      rw [bfiCellSum_gcd_shift_reindex P U V t ht forward F]
      simp only [F,reduced_gcd_eq_iff ht]

#print axioms mem_reducedGcdAxis
#print axioms reducedGcdAxis_subset_Icc_div
#print axioms physical_shift_rows_k_le
#print axioms sum_gcd_fiber_to_axes
#print axioms bfiCellSum_gcd_shift_reindex
#print axioms bfiCellSum_signed_crt_shift_rows
end TwinH2.Linnik
