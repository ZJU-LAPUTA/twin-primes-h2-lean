import H2BFISection8DMean

/-! Complete the sharp c row modulo d*z, preserving all full periods
and the separate gcd losses on the d and z axes. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.MaynardW4 TwinH2.ReciprocalWeil
namespace TwinH2.BFISection8

theorem prefix_phase (m C : ℕ) (y : ℤ) :
    (∑ c ∈ Icc 1 C, phase m 1 y c) = shiftedReciprocalRow m 1 y 0 C := by
  rw [row_eq_nat_prefix]
  symm
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i hi j hj h
    omega
  · intro c hc
    have h := mem_Icc.mp hc
    exact ⟨c-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    simp only [Nat.cast_add,Nat.cast_one]

private theorem split_length (C d z : ℝ) (hd : 0 < d) (hz : 0 < z) :
    (1+C/(d*z))*√(d*z)=√d*√z+(C/√z)/√d := by
  rw [Real.sqrt_mul hd.le,add_mul,one_mul]
  congr 1
  have hd' := (Real.sqrt_pos.mpr hd).ne'
  have hz' := (Real.sqrt_pos.mpr hz).ne'
  conv_lhs => arg 1; rw [← Real.sq_sqrt hd.le,← Real.sq_sqrt hz.le]
  field_simp

theorem completed_rows {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (C D z : ℕ) (y : ℤ), 0 < D → 0 < z → y ≠ 0 →
      ‖∑ d ∈ Icc 1 D, ∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c‖ ≤
        A*((D : ℝ)*z)^ε*√(z.gcd y.natAbs : ℝ)*y.natAbs.divisors.card*(1+Real.log D)*
        (((D : ℝ)*√(D : ℝ))*√(z : ℝ) + ((C : ℝ)*√(D : ℝ))/√(z : ℝ)) := by
  obtain ⟨A,hA,hrow⟩ := long_row_norm hε
  refine ⟨A,hA,fun C D z y hD hz hy => ?_⟩
  let t := y.natAbs
  let G := A*((D : ℝ)*z)^ε * √(z.gcd t : ℝ)
  let L := 1+Real.log D
  let τ : ℝ := t.divisors.card
  have ht : t ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)]
  have hzR : 0 < (z : ℝ) := by exact_mod_cast hz
  have he (d : ℕ) (hd : d ∈ Icc 1 D) :
      ‖∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c‖ ≤
        G*(√(z : ℝ)*(√(d.gcd t : ℝ)*√(d : ℝ)) +
          ((C : ℝ)/√(z : ℝ))*(√(d.gcd t : ℝ)/√(d : ℝ))) := by
    have hd0 := (mem_Icc.mp hd).1
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
    have hm : 0 < d*z := Nat.mul_pos hd0 hz
    have hbig : 0 < (d : ℝ)*z := mul_pos hdR hzR
    have hdz : 0 < (d.gcd t)*(z.gcd t) := Nat.mul_pos (Nat.gcd_pos_of_pos_left t hd0)
      (Nat.gcd_pos_of_pos_left t hz)
    have hg : √((d*z).gcd t : ℝ) ≤ √(d.gcd t : ℝ)*√(z.gcd t : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.le_of_dvd hdz (Nat.gcd_mul_left_dvd_mul_gcd t d z)
    have hp : ((d : ℝ)*z)^ε ≤ ((D : ℝ)*z)^ε :=
      Real.rpow_le_rpow hbig.le (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2)
        (Nat.cast_nonneg _)) hε.le
    rw [prefix_phase]
    apply (hrow (d*z) 1 (-y) 0 C hm (Nat.cast_nonneg _)).trans
    simp only [sub_zero,Int.natAbs_neg,Nat.cast_mul]
    rw [Real.rpow_add hbig,← Real.sqrt_eq_rpow]
    calc
      _ ≤ (1+(C : ℝ)/((d : ℝ)*z))*(A*(√(d.gcd t : ℝ)*√(z.gcd t : ℝ))*
          (√((d : ℝ)*z)*(((D : ℝ)*z)^ε))) := by gcongr
      _ = (A*(((D : ℝ)*z)^ε)*√(z.gcd t : ℝ))*√(d.gcd t : ℝ)*
          ((1+(C : ℝ)/((d : ℝ)*z))*√((d : ℝ)*z)) := by ring
      _ = _ := by rw [split_length _ _ _ hdR hzR]; dsimp [G]; ring
  obtain ⟨hpos,hneg⟩ := d_axis_means D t hD ht
  have hscale : (D : ℝ)*√(D : ℝ)*τ ≤ D*√(D : ℝ)*τ*L :=
    le_mul_of_one_le_right (by dsimp [τ]; positivity) hL
  apply (norm_sum_le _ _).trans ((sum_le_sum he).trans _)
  simp only [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hpos.trans hscale) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hneg (by positivity))) hG).trans_eq
  dsimp [G,τ,L,t]
  ring

#print axioms prefix_phase
#print axioms completed_rows
end TwinH2.BFISection8
