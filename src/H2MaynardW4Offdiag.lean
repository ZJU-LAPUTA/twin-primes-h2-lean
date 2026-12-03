import H2MaynardW4Smooth
import H2MaynardW4Count

/-! The full nonzero numerator term preceding Maynard II (8.7), using
the first moment of its exact multiplicity and complete-sum Weil. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.MaynardW4

theorem divisor_pointwise {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ K*(n : ℝ)^ε := by
  obtain ⟨K,hK,hbound⟩ := divisors_completion_loss hε
  refine ⟨K,hK,fun n hn => ?_⟩
  apply le_trans _ (hbound n hn)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)

theorem signedIndex_size (a : ℤ) {F : Finset ℤ} {S : Finset ℕ} {H : Finset ℤ}
    {L V P : ℕ} (hf : ∀ f ∈ F, f.natAbs ≤ L) (hs : ∀ s ∈ S, s ≤ V)
    (hh : ∀ h ∈ H, h.natAbs ≤ P) (i : Tuple) (hi : i ∈ carrier F S H) :
    (signedIndex a i).2.natAbs ≤ a.natAbs*L*(2*P*V) := by
  have hi' := mem_product.mp hi
  have ht := mem_product.mp hi'.2
  have hp (u : Short) (hu : u ∈ S ×ˢ H) : (productIndex u).natAbs ≤ P*V := by
    rw [productIndex,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hh _ (mem_product.mp hu).2) (hs _ (mem_product.mp hu).1)
  simp only [signedIndex,Int.natAbs_mul]
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (hf _ hi'.1))
  calc
    _ ≤ (productIndex i.2.2).natAbs+(productIndex i.2.1).natAbs := by
      simpa only [sub_eq_add_neg,Int.natAbs_neg] using
        Int.natAbs_add_le (productIndex i.2.2) (-(productIndex i.2.1))
    _ ≤ P*V+P*V := Nat.add_le_add (hp _ ht.2) (hp _ ht.1)
    _ = _ := by ring

theorem offdiagonal_weil {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : ℤ) (F : Finset ℤ) (S : Finset ℕ) (H : Finset ℤ)
      (w : ℕ → ℂ) (B C : ℝ) (L V P : ℕ), 1 ≤ B → 0 < C →
      (∀ f ∈ F, f.natAbs ≤ L) → (∀ s ∈ S, s ≤ V) → (∀ h ∈ H, h.natAbs ≤ P) →
      (∀ s ∈ S, ‖w s‖ ≤ 1) →
      ‖expandedSum a (nonzeroCarrier a F S H) w (rectangle B C)‖ ≤
        K*(F.card : ℝ)*((S.card : ℝ)*H.card)^2*(C+6*B)*(3*C)^(1/2+ε : ℝ)*
          ((a.natAbs*L*(2*P*V) : ℕ) : ℝ)^ε := by
  obtain ⟨A,hA,hrect⟩ := smooth_rectangle_weil hε
  obtain ⟨D,hD,hdiv⟩ := divisor_pointwise hε
  refine ⟨A*D,mul_pos hA hD,fun a F S H w B C L V P hB hC hf hs hh hw => ?_⟩
  let T := nonzeroCarrier a F S H
  let Z := T.image (signedIndex a)
  let Y := a.natAbs*L*(2*P*V)
  let W := A*(C+6*B)*(3*C)^(1/2+ε : ℝ)*(D*(Y : ℝ)^ε)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hk (k : ℕ × ℤ) (hk : k ∈ Z) : ‖rectangle B C k.1 k.2‖ ≤ W := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hi' := mem_filter.mp hi
    have hsize := signedIndex_size a hf hs hh i hi'.1
    have hpos := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi'.2)
    apply (hrect B C _ _ hB hC hi'.2).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (hdiv _ hpos).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsize) hε.le) hD.le
  have hmass : (∑ k ∈ Z, (multiplicity a T k : ℝ)) ≤ (F.card : ℝ)*((S.card : ℝ)*H.card)^2 := by
    exact_mod_cast nonzero_multiplicity_mass a F S H
  apply (expandedSum_norm_le_fibers a T w (rectangle B C) (fun i hi => by
    have hc := mem_product.mp (mem_filter.mp hi).1
    have ht := mem_product.mp hc.2
    exact ⟨hw _ (mem_product.mp ht.1).1,hw _ (mem_product.mp ht.2).1⟩)).trans
  calc
    _ ≤ ∑ k ∈ Z, (multiplicity a T k : ℝ)*W :=
      sum_le_sum fun k h => mul_le_mul_of_nonneg_left (hk k h) (Nat.cast_nonneg _)
    _ = (∑ k ∈ Z, (multiplicity a T k : ℝ))*W := (sum_mul _ _ _).symm
    _ ≤ ((F.card : ℝ)*((S.card : ℝ)*H.card)^2)*W := mul_le_mul_of_nonneg_right hmass hW
    _ = _ := by dsimp [W,Y]; ring

#print axioms signedIndex_size
#print axioms offdiagonal_weil
end TwinH2.MaynardW4
