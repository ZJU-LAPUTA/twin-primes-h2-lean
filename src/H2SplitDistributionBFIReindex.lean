import H2SplitBFIOuter

/-! The exact four outer finite sums on a nonzero CRT shift are reindexed
by the ShiftRow carrier used in the BFI Cauchy estimate. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TwinH2.BFISection8

abbrev PhysicalRowIndex := (ℕ × ℕ) × (ℕ × ℕ)

def physicalShiftGuard (forward : Bool) (t r p d : ℕ) : Prop :=
  (if forward then p<d else d<p) ∧ Nat.ModEq (r*t) p d

def physicalShiftRow (forward : Bool) (t : ℕ) (z : PhysicalRowIndex) : ShiftRow :=
  let r := z.1.1
  let s := z.1.2
  let p := z.2.1
  let d := z.2.2
  ⟨p,s,d,r,(if forward then d-p else p-d)/(r*t)⟩

def physicalShiftRows (forward : Bool) (t : ℕ) (V U P : Finset ℕ) : Finset ShiftRow :=
  (((V ×ˢ U) ×ˢ (P ×ˢ P)).filter
    (fun z => physicalShiftGuard forward t z.1.1 z.2.1 z.2.2)).image (physicalShiftRow forward t)

private theorem physicalShiftRow_injective (forward : Bool) (t : ℕ) :
    Function.Injective (physicalShiftRow forward t) := by
  intro x y he
  exact Prod.ext (Prod.ext (congrArg ShiftRow.r he) (congrArg ShiftRow.s he))
    (Prod.ext (congrArg ShiftRow.p he) (congrArg ShiftRow.d he))

/-- Each actual ordered pair of primes in the indicated shift direction and
residue class appears exactly once, for any weight (including a row integral). -/
theorem physical_shift_sum_reindex (forward : Bool) (t : ℕ) (V U P : Finset ℕ)
    (F : ShiftRow → ℂ) :
    (∑ r ∈ V, ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P,
      if physicalShiftGuard forward t r p d then F (physicalShiftRow forward t ((r,s),(p,d))) else 0) =
    ∑ x ∈ physicalShiftRows forward t V U P, F x := by
  unfold physicalShiftRows
  rw [sum_image (physicalShiftRow_injective forward t).injOn,sum_filter]
  simp only [sum_product]

private theorem modEq_positive_shift {m p d : ℕ} (hm : 0 < m)
    (hd : p<d) (hmod : Nat.ModEq m p d) :
    0<(d-p)/m ∧ d=p+m*((d-p)/m) := by
  have hdiv := (Nat.modEq_iff_dvd' hd.le).mp hmod
  have he := Nat.mul_div_cancel' hdiv
  exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hd) hdiv) hm,by omega⟩

/-- The exact image satisfies the hypotheses used by shift_rows_card
and outer_cauchy_to_energy. -/
theorem physical_shift_rows_spec (forward : Bool) (t : ℕ) (ht : 0<t)
    (V U P : Finset ℕ) (hV : ∀ r∈V, 0<r) {x : ShiftRow}
    (hx : x∈physicalShiftRows forward t V U P) :
    x.r∈V ∧ x.s∈U ∧ x.p∈P ∧ x.d∈P ∧ 0<x.k ∧ shiftAt forward t x := by
  obtain ⟨⟨⟨r,s⟩,p,d⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hprod,hguard⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hprod
  obtain ⟨hr,hs⟩ := mem_product.mp h₁
  obtain ⟨hp,hd⟩ := mem_product.mp h₂
  refine ⟨hr,hs,hp,hd,?_⟩
  have hrt := Nat.mul_pos (hV r hr) ht
  obtain ⟨hdir,hm⟩ := hguard
  cases forward
  · change d<p at hdir
    change 0<(p-d)/(r*t) ∧ p=d+r*(t*((p-d)/(r*t)))
    simpa only [Nat.mul_assoc] using modEq_positive_shift hrt hdir hm.symm
  · change p<d at hdir
    change 0<(d-p)/(r*t) ∧ d=p+r*(t*((d-p)/(r*t)))
    simpa only [Nat.mul_assoc] using modEq_positive_shift hrt hdir hm

#print axioms physical_shift_sum_reindex
#print axioms physical_shift_rows_spec
end TwinH2.BFISection8
