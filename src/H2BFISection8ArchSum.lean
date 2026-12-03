import H2BFISection8DMean

/-! The full (k,h1,h2,j1,j2) first moment of the smooth phase
error |y|/z, including every small j1 or j2. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8

theorem numerator_over_product (a : ℤ) {K H J : ℕ} {i : Index} (hi : i ∈ carrier K H J) :
    ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ) ≤
      ((a.natAbs : ℝ)*K*H)*((i.2.1.2 : ℝ)⁻¹+(i.2.2.2 : ℝ)⁻¹) := by
  obtain ⟨hk,hk',hh,hj,hh',hj'⟩ := carrier_spec hi
  have h1 : (i.2.1.2 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < i.2.1.2 from hj.1).ne'
  have h2 : (i.2.2.2 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < i.2.2.2 from hj'.1).ne'
  have hZ : 0 < (indexZ i : ℝ) := by exact_mod_cast (index_bounds a hi).1
  apply (div_le_iff₀ hZ).2
  have hn : (indexY a i).natAbs ≤ a.natAbs*K*(H*i.2.2.2+H*i.2.1.2) := by
    simp only [indexY,Int.natAbs_mul,Int.natAbs_natCast]
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
    apply (Int.natAbs_add_le ((i.2.1.1 : ℤ)*i.2.2.2) (-((i.2.2.1 : ℤ)*i.2.1.2))).trans
    simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hh.2) (Nat.mul_le_mul_right _ hh'.2)
  apply (by exact_mod_cast hn : ((indexY a i).natAbs : ℝ) ≤
    a.natAbs*K*((H : ℝ)*i.2.2.2+H*i.2.1.2)).trans_eq
  rw [indexZ,Nat.cast_mul]
  field_simp

theorem arch_mass (a : ℤ) (K H J : ℕ) :
    (∑ i ∈ carrier K H J, ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ)) ≤
      2*a.natAbs*(K : ℝ)^2*(H : ℝ)^3*J*(1+Real.log J) := by
  let T := Icc 1 H ×ˢ Icc 1 J
  let w : Short → ℝ := fun u => (u.2 : ℝ)⁻¹
  let B := (a.natAbs : ℝ)*K*H
  let S := ∑ u ∈ T, w u
  have hs : S ≤ (H : ℝ)*(1+Real.log J) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_prefix J) (Nat.cast_nonneg H))
    simp [S,T,w,sum_product]
  have ht : (T.card : ℝ) = H*(J : ℝ) := by simp [T]
  have h2 : (∑ u ∈ T, ∑ v ∈ T, (w u+w v)) = (T.card : ℝ)*S+(T.card : ℝ)*S := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,S]
    rw [← mul_sum]
  apply (sum_le_sum (fun i hi => numerator_over_product a hi)).trans
  calc
    _ = B*((K : ℝ)*((T.card : ℝ)*S+(T.card : ℝ)*S)) := by
      rw [← mul_sum]
      congr 1
      change (∑ i ∈ Icc 1 K ×ˢ (T ×ˢ T), (w i.2.1+w i.2.2)) = _
      simp only [sum_product,h2,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp
    _ ≤ B*((K : ℝ)*((T.card : ℝ)*((H : ℝ)*(1+Real.log J))+
        (T.card : ℝ)*((H : ℝ)*(1+Real.log J)))) := by dsimp only [B]; gcongr
    _ = _ := by rw [ht]; dsimp [B]; ring

#print axioms numerator_over_product
#print axioms arch_mass
end TwinH2.BFISection8
