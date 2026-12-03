import H2MaynardW4Square
import H2MaynardW4Offdiag

/-! The exact positive W3 sum, with the n1 ≡ n2 (mod d f) and product
coprimality restrictions before Maynard II (8.4), grouped by its two
integer products. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.MaynardW4

abbrev Pair := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ
def pairProd (u : Pair) : ℕ := u.1*u.2
def tripleProd (v : Triple) : ℕ := v.1*v.2.1*v.2.2

theorem pair_product_fiber (U : Finset Pair) (b : ℕ) (hb : 0 < b) :
    (U.filter (fun u => pairProd u=b)).card ≤ b.divisors.card := by
  let D := U.filter (fun u => pairProd u=b)
  have inj : Set.InjOn Prod.fst (↑D : Set Pair) := by
    intro u hu v hv he
    have eu := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2
    change u.1=v.1 at he
    have hp : 0 < u.1 := by
      by_contra! hn
      have hz : u.1=0 := Nat.eq_zero_of_le_zero hn
      simp [pairProd,hz] at eu
      omega
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left hp
    simpa only [pairProd,he] using eu.trans ev.symm
  have sub : D.image Prod.fst ⊆ b.divisors := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hu).2 ▸ dvd_mul_right u.1 u.2,hb.ne'⟩
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)

theorem triple_product_fiber (U : Finset Triple) (c : ℕ) (hc : 0 < c) :
    (U.filter (fun v => tripleProd v=c)).card ≤ c.divisors.card^2 := by
  let D := U.filter (fun v => tripleProd v=c)
  let key : Triple → Pair := fun v => (v.1,v.2.1)
  have inj : Set.InjOn key (↑D : Set Triple) := by
    intro u hu v hv he
    have eu := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2
    have h1 : u.1=v.1 := congrArg (fun p : Pair => p.1) he
    have h2 : u.2.1=v.2.1 := congrArg (fun p : Pair => p.2) he
    have hp : 0<u.1*u.2.1 := by
      by_contra! hn
      have hz := Nat.eq_zero_of_le_zero hn
      simp [tripleProd,hz] at eu
      omega
    apply Prod.ext h1 (Prod.ext h2 ?_)
    apply Nat.eq_of_mul_eq_mul_left hp
    simpa only [tripleProd,h1,h2] using eu.trans ev.symm
  have sub : D.image key ⊆ c.divisors ×ˢ c.divisors := by
    intro m hm
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hm
    have eu := (mem_filter.mp hu).2
    refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hc.ne'⟩,Nat.mem_divisors.mpr ⟨?_,hc.ne'⟩⟩
    · rw [← eu]
      exact (dvd_mul_right u.1 u.2.1).trans (dvd_mul_right _ u.2.2)
    · rw [← eu]
      exact (dvd_mul_left u.2.1 u.1).trans (dvd_mul_right _ u.2.2)
  apply (card_image_of_injOn inj).symm.le.trans (card_le_card sub) |>.trans_eq
  simp [pow_two]

theorem sum_by_value {α : Type} (T : Finset α) (p : α → ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ T, g (p i) = ∑ b ∈ T.image p, ((T.filter (fun i => p i=b)).card : ℝ)*g b := by
  rw [← sum_fiberwise_of_maps_to (s:=T) (t:=T.image p) (g:=p)
    (fun i hi => mem_image_of_mem _ hi) (fun i => g (p i))]
  apply sum_congr rfl
  intro b hb
  calc
    _ = ∑ _i ∈ T.filter (fun i => p i=b), g b :=
      sum_congr rfl (fun i hi => congrArg g (mem_filter.mp hi).2)
    _ = _ := by simp

def energy (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ)
    (b c : ℕ) : ℝ := ∑ f ∈ F, (square a f b c S H w).re

theorem energy_nonneg (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) (b c : ℕ) : 0 ≤ energy a F S H w b c := by
  apply sum_nonneg
  intro f hf
  simp only [square,Complex.ofReal_re]
  positivity

def w3On (a : ℤ) (d : ℕ) (F : Finset ℤ) (U : Finset Pair) (V : Finset Triple)
    (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) : ℝ :=
  ∑ u ∈ U, ∑ v ∈ V, ∑ f ∈ F,
    if Int.ModEq ((d : ℤ)*f) (v.1 : ℤ) (u.1 : ℤ) ∧ (pairProd u).Coprime (tripleProd v)
    then (square a f (pairProd u) (tripleProd v) S H w).re else 0

/-- u = (n₂,r₁), v = (n₁,r₂,s₂). All original factor labels survive
until their two positive multiplicities have been bounded. -/
def w3 (a : ℤ) (d : ℕ) (F : Finset ℤ) (N R S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) : ℝ :=
  w3On a d F (N ×ˢ R) (N ×ˢ (R ×ˢ S)) (S.filter (fun s => s.Coprime a.natAbs)) H w

theorem w3_grouped (a : ℤ) (d : ℕ) (F : Finset ℤ) (U : Finset Pair) (V : Finset Triple)
    (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ)
    (hu : ∀ u ∈ U, 0 < pairProd u) (hv : ∀ v ∈ V, 0 < tripleProd v) :
    w3On a d F U V S H w ≤ ∑ b ∈ U.image pairProd, ∑ c ∈ V.image tripleProd,
      (b.divisors.card : ℝ)*(c.divisors.card : ℝ)^2*energy a F S H w b c := by
  let E := energy a F S H w
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ V, E (pairProd u) (tripleProd v) := by
      apply sum_le_sum; intro u uin
      apply sum_le_sum; intro v vin
      apply sum_le_sum; intro f fin
      split_ifs
      · rfl
      · simp only [square,Complex.ofReal_re]; positivity
    _ = ∑ b ∈ U.image pairProd, ((U.filter (fun u => pairProd u=b)).card : ℝ)*
        ∑ v ∈ V, E b (tripleProd v) :=
      sum_by_value U pairProd (fun b => ∑ v ∈ V, E b (tripleProd v))
    _ ≤ _ := by
      apply sum_le_sum; intro b bin
      rw [sum_by_value V tripleProd (E b),mul_sum]
      apply sum_le_sum; intro c cin
      have hbp : 0<b := by obtain ⟨u,uin,rfl⟩ := mem_image.mp bin; exact hu u uin
      have hcp : 0<c := by obtain ⟨v,vin,rfl⟩ := mem_image.mp cin; exact hv v vin
      have hb : ((U.filter (fun u => pairProd u=b)).card : ℝ) ≤ b.divisors.card :=
        by exact_mod_cast pair_product_fiber U b hbp
      have hc : ((V.filter (fun v => tripleProd v=c)).card : ℝ) ≤ (c.divisors.card : ℝ)^2 :=
        by exact_mod_cast triple_product_fiber V c hcp
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hb hc (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (energy_nonneg ..)

#print axioms pair_product_fiber
#print axioms triple_product_fiber
#print axioms w3_grouped
end TwinH2.MaynardW4
