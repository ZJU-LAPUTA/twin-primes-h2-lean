import H2SplitDistributionBFIGcdRows
import H2BFISignedPhysicalRow
import H2LinnikTruncation

/-! The genuine complex modulus weight and symmetric Fourier truncation
as two shift directions and two frequency signs, with exact ShiftRows. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik

private theorem signed_interval_sum (F : ℤ → ℂ) (h₀ : F 0=0) (H : ℕ) :
    (∑ h ∈ Icc (-(H:ℤ)) H, F h) =
      (∑ h ∈ Icc 1 H, F (h:ℤ)) + ∑ h ∈ Icc 1 H, F (-(h:ℤ)) := by
  have hi (n : ℕ) : Icc (-(↑(n+1):ℤ)) ↑(n+1) =
      insert (-(↑(n+1):ℤ)) (insert (↑(n+1):ℤ) (Icc (-(n:ℤ)) n)) := by
    ext x
    simp only [mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
    omega
  have hn (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  induction H with
  | zero => simp [h₀]
  | succ H ih =>
    have hp : (↑(H+1):ℤ)∉Icc (-(H:ℤ)) H := by simp
    have hm : (-(↑(H+1):ℤ))∉insert (↑(H+1):ℤ) (Icc (-(H:ℤ)) H) := by
      simp only [mem_insert,mem_Icc,Nat.cast_add,Nat.cast_one]
      omega
    have hk : H+1∉Icc 1 H := by simp
    rw [hi H,hn H]
    simp only [sum_insert hm,sum_insert hp,sum_insert hk,ih]
    ring

theorem crtNonzeroTruncation_eq_signed (M : ℝ) (d₁ d₂ p d H : ℕ) :
    crtNonzeroTruncation M d₁ d₂ p d H =
      (∑ h ∈ Icc 1 H, crtNonzeroFrequency M d₁ d₂ p d (rowSign true*(h:ℤ))) +
       ∑ h ∈ Icc 1 H, crtNonzeroFrequency M d₁ d₂ p d (rowSign false*(h:ℤ)) := by
  simpa only [crtNonzeroTruncation,rowSign,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
    using signed_interval_sum (crtNonzeroFrequency M d₁ d₂ p d) (crtNonzeroFrequency_zero M d₁ d₂ p d) H

/-- The original coefficient separates as r*conj(f(t*s)) times the genuine
signed Fourier row, retaining any modulus set and both independent factors. -/
theorem bfiCellSum_fixed_gcd_to_physical_row (P U V D : Finset ℕ) (t H : ℕ) (ht : 0<t)
    (forward positiveFrequency : Bool) (M : ℝ) (f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ (if forward then p<d else d<p) then
        (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
        ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (r*i) (r*b) p d (rowSign positiveFrequency*(h:ℤ))
      else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
      ((x.r:ℂ)*star (f (t*x.s))) * bfiSignedPhysicalRow D (reducedGcdAxis t U) t H M f positiveFrequency x := by
  let W : BoxKernel := fun r i b _ _ => if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0
  rw [bfiCellSum_signed_crt_shift_rows P U V t H ht forward positiveFrequency M W]
  apply sum_congr rfl
  intro x _
  unfold bfiSignedPhysicalRow
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [W]
  by_cases hg : (t*j).gcd (t*x.s)=t
  · rw [if_pos hg]
    by_cases hd : x.r*(t*j)∈D ∧ x.r*(t*x.s)∈D
    · rw [if_pos hd,if_pos ⟨hd.1,hd.2,hg⟩,← mul_sum]
      ring
    · rw [if_neg hd,if_neg (fun h => hd ⟨h.1,h.2.1⟩),zero_mul,mul_zero]
  · rw [if_neg hg,if_neg (fun h => hg h.2.2),mul_zero]

/-- The full complex, fixed-gcd, off-diagonal, symmetric truncation is the
sum of exactly four physical row families. Each contains the original weights. -/
theorem bfiCellSum_truncation_to_physical_rows (P U V D : Finset ℕ)
    (t H : ℕ) (ht : 0<t) (M : ℝ) (f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ p≠d then (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
        crtNonzeroTruncation M (r*i) (r*b) p d H else 0) =
    ∑ forward : Bool, ∑ positiveFrequency : Bool,
      ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
        ((x.r:ℂ)*star (f (t*x.s))) *
          bfiSignedPhysicalRow D (reducedGcdAxis t U) t H M f positiveFrequency x := by
  let F (forward v : Bool) : BoxKernel := fun r i b p d =>
    if i.gcd b=t ∧ (if forward then p<d else d<p) then
      (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
        ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (r*i) (r*b) p d (rowSign v*(h:ℤ))
    else 0
  calc
    _ = bfiCellSum P U V (fun r i b p d => ∑ e : Bool, ∑ v : Bool, F e v r i b p d) := by
      apply congrArg (bfiCellSum P U V)
      funext r i b p d
      simp only [Fintype.sum_bool,F,Bool.false_eq_true,if_false,if_true]
      by_cases hg : i.gcd b=t
      · rcases lt_trichotomy p d with h | h | h
        · simp [hg,h,h.ne,h.not_gt,crtNonzeroTruncation_eq_signed,mul_add]
        · subst d
          simp
        · simp [hg,h,h.ne',h.not_gt,crtNonzeroTruncation_eq_signed,mul_add]
      · simp [hg]
    _ = ∑ e : Bool, ∑ v : Bool, bfiCellSum P U V (F e v) := by
      simp only [Fintype.sum_bool,bfiCellSum,sum_add_distrib]
    _ = _ := sum_congr rfl (fun e _ => sum_congr rfl (fun v _ =>
      bfiCellSum_fixed_gcd_to_physical_row P U V D t H ht e v M f))

private theorem bfiCellSum_sum_index (P U V A : Finset ℕ) (G : ℕ → BoxKernel) :
    bfiCellSum P U V (fun r i b p d => ∑ t ∈ A, G t r i b p d) =
      ∑ t ∈ A, bfiCellSum P U V (G t) := by
  induction A using Finset.induction_on with
  | empty => simp [bfiCellSum]
  | insert t A ht ih =>
    simp only [sum_insert ht]
    rw [← ih]
    simp only [bfiCellSum,sum_add_distrib]

/-- The complete varying-height, off-diagonal complex truncation on a true
modulus rectangle. No gcd, shift, compatibility, or frequency signs are
assumed on the original fivefold sum. Empty windows are included. -/
theorem bfiCellSum_truncation_all_gcd_physical_rows (P U V D : Finset ℕ)
    (T : ℕ) (hU : U⊆Icc 1 T) (hD : ∀ r∈V, ∀ i∈U, r*i∈D)
    (H : ℕ → ℕ) (M : ℝ) (f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b p d =>
      (if p≠d then (r:ℂ)*(f i*star (f b)) else 0) *
        crtNonzeroTruncation M (r*i) (r*b) p d (H (i.gcd b))) =
    ∑ t ∈ Icc 1 T, ∑ forward : Bool, ∑ positiveFrequency : Bool,
      ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
        ((x.r:ℂ)*star (f (t*x.s))) *
          bfiSignedPhysicalRow D (reducedGcdAxis t U) t (H t) M f positiveFrequency x := by
  let G (t : ℕ) : BoxKernel := fun r i b p d => if i.gcd b=t ∧ p≠d then
    (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
      crtNonzeroTruncation M (r*i) (r*b) p d (H t) else 0
  calc
    _ = bfiCellSum P U V (fun r i b p d => ∑ t ∈ Icc 1 T, G t r i b p d) := by
      unfold bfiCellSum
      apply sum_congr rfl; intro r hr
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro b hb
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro d _
      have hu := mem_Icc.mp (hU hi)
      have hmem : i.gcd b∈Icc 1 T := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left b hu.1,
        (Nat.le_of_dvd hu.1 (Nat.gcd_dvd_left i b)).trans hu.2⟩
      have hpair := And.intro (hD r hr i hi) (hD r hr b hb)
      have hsum (F : ℕ → ℂ) : (∑ t ∈ Icc 1 T, if i.gcd b=t then F t else 0)=F (i.gcd b) := by
        rw [sum_eq_single (i.gcd b)]
        · exact if_pos rfl
        · intro t _ hne; exact if_neg hne.symm
        · exact fun h => (h hmem).elim
      by_cases hn : p≠d
      · have guard (t : ℕ) : (i.gcd b=t ∧ p≠d) ↔ i.gcd b=t :=
          ⟨And.left,fun h => ⟨h,hn⟩⟩
        simp only [G,if_pos hn,guard,if_pos hpair]
        exact (hsum (fun t => (r:ℂ)*(f i*star (f b)) *
          crtNonzeroTruncation M (r*i) (r*b) p d (H t))).symm
      · simp [G,hn]
    _ = ∑ t ∈ Icc 1 T, bfiCellSum P U V (G t) := bfiCellSum_sum_index P U V _ G
    _ = _ := sum_congr rfl (fun t ht =>
      bfiCellSum_truncation_to_physical_rows P U V D t (H t) (mem_Icc.mp ht).1 M f)

#print axioms crtNonzeroTruncation_eq_signed
#print axioms bfiCellSum_fixed_gcd_to_physical_row
#print axioms bfiCellSum_truncation_to_physical_rows
#print axioms bfiCellSum_truncation_all_gcd_physical_rows
end TwinH2.Linnik
