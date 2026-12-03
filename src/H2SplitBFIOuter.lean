import H2SplitFouvryGruppCoprime
import H2BFISection8Definitions

/-! The Cauchy step into the finite BFI square on a fixed common divisor
and sign. The recovered prime/modulus factorization has multiplicity one. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8

@[ext] structure ShiftRow where
  p : ℕ
  s : ℕ
  d : ℕ
  r : ℕ
  k : ℕ
deriving DecidableEq

/-- The two possible signs of the nonzero physical shift n₂−n₁. -/
def shiftAt (forward : Bool) (t : ℕ) (x : ShiftRow) : Prop :=
  if forward then x.d = x.p+x.r*(t*x.k) else x.p = x.d+x.r*(t*x.k)

private def address (x : ShiftRow) : ℕ × ℕ × ℕ := (x.p*x.s,x.d,x.k)

def bfiRowValue (A : ℤ) (H J : ℕ) (α : ℕ → ℕ → ℂ) (c d k : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 H ×ˢ Icc 1 J, α y.1 y.2 * atom A c d k y

/-- For fixed t and shift direction the physical multiplicity of (c,d,k)
equals at most one, including composite small modulus factors. -/
private theorem address_inj {P U : Finset ℕ} (O : Finset ShiftRow) (t : ℕ) (ht : 0<t)
    (forward : Bool) (hi : Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) (P.product U))
    (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ 0<x.k ∧ shiftAt forward t x) :
    Set.InjOn address O := by
  intro x hx y hy he
  obtain ⟨hp,hs,hk,hxshift⟩ := hO x hx
  obtain ⟨hp',hs',_,hyshift⟩ := hO y hy
  have hc : x.p*x.s=y.p*y.s := congrArg Prod.fst he
  have hdk : (x.d,x.k)=(y.d,y.k) := congrArg Prod.snd he
  have hd := congrArg Prod.fst hdk
  have hke := congrArg Prod.snd hdk
  have hps : (x.p,x.s)=(y.p,y.s) := hi (mem_product.mpr ⟨hp,hs⟩) (mem_product.mpr ⟨hp',hs'⟩) hc
  obtain ⟨hpe,hse⟩ := Prod.mk.inj hps
  change x.d=y.d at hd
  change x.k=y.k at hke
  have hrr : x.r*(t*x.k)=y.r*(t*x.k) := by
    unfold shiftAt at hxshift hyshift
    rw [← hd,← hpe,← hke] at hyshift
    cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hxshift hyshift <;> omega
  exact ShiftRow.ext hpe hse hd (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ht hk) hrr) hke

/-- Cauchy pays exactly the outer squared weights, for every separated
bounded or unbounded joint coefficient. Nonnegativity permits omitting
all unoccupied (c,d,k) after the square. -/
theorem outer_cauchy_to_energy (A : ℤ) (C D K H J : ℕ) (O : Finset ShiftRow)
    (P U : Finset ℕ) (t : ℕ) (ht : 0<t) (forward : Bool)
    (hi : Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) (P.product U))
    (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ shiftAt forward t x ∧
      x.p*x.s ∈ Icc 1 C ∧ x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K)
    (W : ShiftRow → ℂ) (α : ℕ → ℕ → ℂ) :
    ‖∑ x ∈ O, W x*bfiRowValue A H J α (x.p*x.s) x.d x.k‖^2 ≤
      (∑ x ∈ O, ‖W x‖^2)*energy A C D K H J α := by
  let F := fun z : ℕ×ℕ×ℕ => bfiRowValue A H J α z.1 z.2.1 z.2.2
  let T := Icc 1 C ×ˢ (Icc 1 D ×ˢ Icc 1 K)
  have hinj := address_inj O t ht forward hi (fun x hx => by
    obtain ⟨hp,hs,hm,_,_,hk⟩ := hO x hx
    exact ⟨hp,hs,(mem_Icc.mp hk).1,hm⟩)
  have hsub : O.image address ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,_,hc,hd,hk⟩ := hO x hx
    exact mem_product.mpr ⟨hc,mem_product.mpr ⟨hd,hk⟩⟩
  have hrow : (∑ x ∈ O, ‖F (address x)‖^2) ≤ energy A C D K H J α := by
    calc
      _ = ∑ z ∈ O.image address, ‖F z‖^2 := (sum_image hinj).symm
      _ ≤ ∑ z ∈ T, ‖F z‖^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        calc
          _ = ∑ c ∈ Icc 1 C, ∑ z ∈ Icc 1 D ×ˢ Icc 1 K, ‖F (c,z)‖^2 :=
            sum_product' (Icc 1 C) (Icc 1 D ×ˢ Icc 1 K) (fun c z => ‖F (c,z)‖^2)
          _ = _ := sum_congr rfl (fun c _ =>
            sum_product' (Icc 1 D) (Icc 1 K) (fun d k => ‖F (c,d,k)‖^2))
  have hnorm := norm_sum_le O (fun x => W x * F (address x))
  simp only [norm_mul] at hnorm
  exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq O (fun x => ‖W x‖) (fun x => ‖F (address x)‖))).trans
      (mul_le_mul_of_nonneg_left hrow (sum_nonneg (fun _ _ => sq_nonneg _)))

/-- Fixing p,s,r,k and the sign recovers d. This bound for the outer
weights retains the K=N/(rt) saving without a divisor estimate. -/
theorem shift_rows_card (O : Finset ShiftRow) (t : ℕ) (forward : Bool)
    (P U V B : Finset ℕ) (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ x.r ∈ V ∧ x.k ∈ B ∧
      shiftAt forward t x) :
    O.card ≤ P.card*U.card*(V.card*B.card) := by
  let F := fun x : ShiftRow => ((x.p,x.s),(x.r,x.k))
  have hinj : Set.InjOn F O := by
    intro x hx y hy he
    obtain ⟨hp,hs⟩ := Prod.mk.inj (congrArg Prod.fst he)
    obtain ⟨hr,hk⟩ := Prod.mk.inj (congrArg Prod.snd he)
    change x.p=y.p at hp
    change x.s=y.s at hs
    change x.r=y.r at hr
    change x.k=y.k at hk
    obtain ⟨_,_,_,_,hx'⟩ := hO x hx
    obtain ⟨_,_,_,_,hy'⟩ := hO y hy
    unfold shiftAt at hx' hy'
    rw [← hp,← hr,← hk] at hy'
    have hd : x.d=y.d := by
      cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hx' hy' <;> omega
    exact ShiftRow.ext hp hs hd hr hk
  have hsub : O.image F ⊆ (P ×ˢ U) ×ˢ (V ×ˢ B) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hs,hr,hk,_⟩ := hO x hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨hp,hs⟩,mem_product.mpr ⟨hr,hk⟩⟩
  calc
    _ = (O.image F).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := (card_le_card hsub).trans_eq (by simp only [card_product])

end TwinH2.BFISection8

#print axioms TwinH2.BFISection8.outer_cauchy_to_energy
#print axioms TwinH2.BFISection8.shift_rows_card
