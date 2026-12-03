import H2BFISection8Square
import H2MaynardW3Fibers

/-! The zero-numerator contribution for arbitrary joint alpha(h,j)
via the actual two representations of the same positive product. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8

def diagonal (a : ℤ) (K H J : ℕ) := (carrier K H J).filter (fun i => indexY a i = 0)
def offDiagonal (a : ℤ) (K H J : ℕ) := (carrier K H J).filter (fun i => indexY a i ≠ 0)

private def swapJ (i : Index) : Index :=
  (i.1,((i.2.1.1,i.2.2.2),(i.2.2.1,i.2.1.2)))

private theorem card_filter_real {β : Type} (S : Finset β) (P : β → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ v ∈ S, (if P v then 1 else 0 : ℝ) := by
  rw [← sum_filter]; simp

theorem diagonal_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (K H J : ℕ), a ≠ 0 →
      ((diagonal a K H J).card : ℝ) ≤ A*((H : ℝ)*J)^ε*K*H*J := by
  obtain ⟨A,hA,hdiv⟩ := TwinH2.MaynardW4.divisor_pointwise hε
  refine ⟨A,hA,fun a K H J ha => ?_⟩
  let T := Icc 1 H ×ˢ Icc 1 J
  let E := (carrier K H J).filter (fun i => TwinH2.MaynardW4.pairProd i.2.2 =
    TwinH2.MaynardW4.pairProd i.2.1)
  have hs : (diagonal a K H J).image swapJ ⊆ E := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hz := (mem_filter.mp hi).2
    have h := (mem_filter.mp hi).1
    have hk := (carrier_spec h).1
    have hk' : (i.1 : ℤ) ≠ 0 := by exact_mod_cast (show 0 < i.1 from hk).ne'
    simp only [indexY,mul_eq_zero,ha,hk',false_or,sub_eq_zero] at hz
    apply mem_filter.mpr
    constructor
    · simp only [carrier,mem_product,swapJ] at h ⊢
      exact ⟨h.1,⟨h.2.1.1,h.2.2.2⟩,⟨h.2.2.1,h.2.1.2⟩⟩
    · change i.2.2.1*i.2.1.2=i.2.1.1*i.2.2.2
      exact_mod_cast hz.symm
  have hinj : Set.InjOn swapJ (↑(diagonal a K H J) : Set Index) := by
    intro i hi w hw he
    exact congrArg swapJ he
  have hcard : ((diagonal a K H J).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast (card_image_of_injOn hinj).symm.le.trans (card_le_card hs)
  have hbound (u : Short) (hu : u ∈ T) :
      ((T.filter (fun v => TwinH2.MaynardW4.pairProd v = TwinH2.MaynardW4.pairProd u)).card : ℝ)
        ≤ A*((H : ℝ)*J)^ε := by
    have h1 := mem_Icc.mp (mem_product.mp hu).1
    have h2 := mem_Icc.mp (mem_product.mp hu).2
    have hp : 0 < TwinH2.MaynardW4.pairProd u := Nat.mul_pos h1.1 h2.1
    apply (by exact_mod_cast TwinH2.MaynardW4.pair_product_fiber T _ hp :
       _ ≤ ((TwinH2.MaynardW4.pairProd u).divisors.card : ℝ)).trans
    apply (hdiv _ hp).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul h1.2 h2.2) hε.le
  apply hcard.trans
  calc
    _ = (K : ℝ)*∑ u ∈ T, ((T.filter (fun v =>
        TwinH2.MaynardW4.pairProd v = TwinH2.MaynardW4.pairProd u)).card : ℝ) := by
      simp only [E,card_filter_real,carrier,T,sum_product]
      simp
    _ ≤ (K : ℝ)*∑ _u ∈ T, A*((H : ℝ)*J)^ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum hbound) (Nat.cast_nonneg _)
    _ = _ := by simp [T,card_product]; ring

theorem diagonal_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      a ≠ 0 → (∀ h j, ‖α h j‖ ≤ 1) →
      ‖∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
        A*((H : ℝ)*J)^ε*C*D*K*H*J := by
  obtain ⟨A,hA,hd⟩ := diagonal_mass hε
  refine ⟨A,hA,fun a C D K H J α ha hw => ?_⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ diagonal a K H J, (C : ℝ)*D := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (joint_coefficient_norm α hw i)
        (rect_trivial C D _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (hd a K H J ha) (by positivity)).trans_eq
      ring

#print axioms diagonal_mass
#print axioms diagonal_sum
end TwinH2.BFISection8
