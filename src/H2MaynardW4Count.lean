import H2QGcdMean

/-! The finite (z,y) fibers, complex short coefficients, and zero-product
collisions of the W4 expansion in Maynard II §8. The frequency labels in
the two product arguments are interchanged after expanding the square. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.MaynardW4

abbrev Short := ℕ × ℤ
abbrev Tuple := ℤ × (Short × Short)

def productIndex (u : Short) : ℤ := u.2*(u.1 : ℤ)
def signedIndex (a : ℤ) (i : Tuple) : ℕ × ℤ :=
  (i.2.1.1*i.2.2.1, a*i.1*(productIndex i.2.2-productIndex i.2.1))
def carrier (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ) : Finset Tuple :=
  F ×ˢ ((S ×ˢ H) ×ˢ (S ×ˢ H))
def nonzeroCarrier (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ) : Finset Tuple :=
  (carrier F S H).filter (fun i => (signedIndex a i).2 ≠ 0)
def multiplicity (a : ℤ) (T : Finset Tuple) (k : ℕ × ℤ) : ℕ :=
  (T.filter (fun i => signedIndex a i = k)).card

theorem multiplicity_mass (a : ℤ) (T : Finset Tuple) :
    ∑ k ∈ T.image (signedIndex a), multiplicity a T k = T.card := by
  have h := sum_fiberwise_of_maps_to (s:=T) (t:=T.image (signedIndex a)) (g:=signedIndex a)
    (fun i hi => mem_image_of_mem _ hi) (fun _ => (1 : ℕ))
  simpa [multiplicity] using h

theorem nonzero_multiplicity_mass (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ) :
    let T := nonzeroCarrier a F S H
    ∑ k ∈ T.image (signedIndex a), multiplicity a T k ≤ F.card*(S.card*H.card)^2 := by
  dsimp only
  rw [multiplicity_mass]
  apply (card_le_card (filter_subset _ _)).trans_eq
  simp [carrier,card_product,pow_two]

def coefficient (w : ℕ → ℂ) (i : Tuple) : ℂ := w i.2.1.1*conj (w i.2.2.1)

def expandedSum (a : ℤ) (T : Finset Tuple) (w : ℕ → ℂ) (K : ℕ → ℤ → ℂ) : ℂ :=
  ∑ i ∈ T, coefficient w i*K (signedIndex a i).1 (signedIndex a i).2

theorem expandedSum_split (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ)
    (w : ℕ → ℂ) (K : ℕ → ℤ → ℂ) :
    expandedSum a (carrier F S H) w K =
      expandedSum a ((carrier F S H).filter (fun i => (signedIndex a i).2 = 0)) w K +
      expandedSum a (nonzeroCarrier a F S H) w K := by
  unfold expandedSum nonzeroCarrier
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem expandedSum_norm_le_fibers (a : ℤ) (T : Finset Tuple) (w : ℕ → ℂ)
    (K : ℕ → ℤ → ℂ) (hw : ∀ i ∈ T, ‖w i.2.1.1‖ ≤ 1 ∧ ‖w i.2.2.1‖ ≤ 1) :
    ‖expandedSum a T w K‖ ≤ ∑ k ∈ T.image (signedIndex a),
      (multiplicity a T k : ℝ)*‖K k.1 k.2‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ T, ‖K (signedIndex a i).1 (signedIndex a i).2‖ := by
      apply sum_le_sum
      intro i hi
      simp only [coefficient,norm_mul,Complex.norm_conj]
      have h := mul_le_mul (hw i hi).1 (hw i hi).2 (norm_nonneg _) zero_le_one
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = _ := by
      have h := sum_fiberwise_of_maps_to (s:=T) (t:=T.image (signedIndex a)) (g:=signedIndex a)
        (fun i hi => mem_image_of_mem _ hi) (fun i => ‖K (signedIndex a i).1 (signedIndex a i).2‖)
      rw [← h]
      apply sum_congr rfl
      intro k hk
      calc
        _ = ∑ _i ∈ T.filter (fun i => signedIndex a i = k), ‖K k.1 k.2‖ := by
          apply sum_congr rfl
          intro i hi
          rw [(mem_filter.mp hi).2]
        _ = _ := by simp [multiplicity]

/-- For a fixed nonzero short product, the modulus factor determines its
signed frequency, and it must be a positive divisor of the product. -/
theorem diagonal_fiber_card (T : Finset Short) (hpos : ∀ u ∈ T, 0 < u.1)
    (d : ℤ) (hd : d ≠ 0) :
    (T.filter (fun u => productIndex u = d)).card ≤ d.natAbs.divisors.card := by
  let D := T.filter (fun u => productIndex u = d)
  have inj : Set.InjOn Prod.fst (↑D : Set Short) := by
    intro u hu v hv he
    have heu := (mem_filter.mp hu).2
    have hev := (mem_filter.mp hv).2
    have hfactor : (u.1 : ℤ) ≠ 0 := by exact_mod_cast (hpos u (mem_filter.mp hu).1).ne'
    apply Prod.ext he
    change u.1=v.1 at he
    have hh : u.2*(u.1 : ℤ) = v.2*(u.1 : ℤ) := by
      simpa only [productIndex,he] using heu.trans hev.symm
    exact mul_right_cancel₀ hfactor hh
  have sub : D.image Prod.fst ⊆ d.natAbs.divisors := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    refine Nat.mem_divisors.mpr ⟨?_,Int.natAbs_ne_zero.mpr hd⟩
    rw [← (mem_filter.mp hu).2,productIndex,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_left _ _
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)

#print axioms multiplicity_mass
#print axioms nonzero_multiplicity_mass
#print axioms expandedSum_split
#print axioms expandedSum_norm_le_fibers
#print axioms diagonal_fiber_card
end TwinH2.MaynardW4
