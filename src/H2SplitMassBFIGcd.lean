import H2BFISection8Definitions
import H2QGcdMean

/-! The determinant in the joint square, including a zero determinant. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace TwinH2.BFISection8

private theorem reduced_determinant_dvd {u v : ℕ} (huv : u.Coprime v) (h l : ℕ) :
    u.gcd (((h : ℤ)*v-l*u).natAbs) ∣ h.gcd u := by
  let d := u.gcd (((h : ℤ)*v-l*u).natAbs)
  have hdu : d ∣ u := Nat.gcd_dvd_left _ _
  have hdu' : (d : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr hdu
  have hdt : (d : ℤ) ∣ (h : ℤ)*v-l*u :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  have hdph : (d : ℤ) ∣ (h : ℤ)*v := by
    simpa only [sub_add_cancel] using dvd_add hdt (dvd_mul_of_dvd_right hdu' (l : ℤ))
  have hdph' : d ∣ h*v := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdph)
  exact Nat.dvd_gcd ((huv.of_dvd_left hdu).dvd_of_dvd_mul_right hdph') hdu

/-- The common divisor of the two denominators occurs only once after taking
the square root. This statement also holds on the proportional diagonal. -/
theorem determinant_sqrt_gcd (a : ℤ) (ha : a ≠ 0) (k h l j b : ℕ)
    (hj : 0 < j) (hb : 0 < b) :
    sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ) ≤
      (a.natAbs : ℝ)*(j.gcd b : ℝ)*(k.gcd (j*b) : ℝ)*(h.gcd j : ℝ)*(l.gcd b : ℝ) := by
  let g := j.gcd b
  let u := j/g
  let v := b/g
  let t : ℤ := (h : ℤ)*v-l*u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hj
  have hgu : g*u = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgv : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hu : u ∣ j := hgu ▸ dvd_mul_left u g
  have hv : v ∣ b := hgv ▸ dvd_mul_left v g
  have h₁ : u.gcd t.natAbs ∣ h.gcd j :=
    (reduced_determinant_dvd huv h l).trans (Nat.gcd_dvd_gcd_of_dvd_right h hu)
  have h₂ : v.gcd t.natAbs ∣ l.gcd b := by
    have ht : (l : ℤ)*u-h*v = -t := by dsimp only [t]; ring
    simpa only [ht,Int.natAbs_neg] using
      (reduced_determinant_dvd huv.symm l h).trans (Nat.gcd_dvd_gcd_of_dvd_right l hv)
  have hprod : (u*v).gcd t.natAbs ∣ h.gcd j * l.gcd b :=
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul h₁ h₂)
  have hk : (u*v).gcd k ∣ k.gcd (j*b) := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.mul_dvd_mul hu hv)
  let m := a.natAbs * k.gcd (j*b) * (h.gcd j * l.gcd b)
  have hm : (u*v).gcd (a.natAbs*k*t.natAbs) ∣ m := by
    apply (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
    apply Nat.mul_dvd_mul _ hprod
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hk)
  have hd : (g*(u*v)).gcd (a.natAbs*k*t.natAbs) ∣ g*m :=
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hm)
  have hjb : j*b = g*(g*(u*v)) := by rw [← hgu,← hgv]; ring
  have hy : a*(k : ℤ)*((h : ℤ)*b-l*j) = (g : ℤ)*(a*k*t) := by
    rw [← hgu,← hgv]
    push_cast
    dsimp only [t]
    ring
  have hD : (j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) ∣ (g*m)^2 := by
    rw [hjb,hy,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.gcd_mul_left]
    exact (Nat.mul_dvd_mul_left g hd).trans ⟨m,by ring⟩
  have hmpos : 0 < m := by
    exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha)
      (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hj hb))) (Nat.mul_pos
      (Nat.gcd_pos_of_pos_right _ hj) (Nat.gcd_pos_of_pos_right _ hb))
  have hbound := Nat.le_of_dvd (pow_pos (Nat.mul_pos hg hmpos) 2) hD
  have hr : sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ) ≤
      ((g*m : ℕ) : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hbound⟩
  simpa only [m,g,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hr

theorem gcd_row_Icc (N v : ℕ) (hv : 0 < v) :
    (∑ c ∈ Icc 1 N, (c.gcd v : ℝ)) ≤ (N : ℝ)*(v.divisors.card : ℝ) := by
  have h : Icc 1 N = Ioc 0 N := by ext c; simp only [mem_Icc,mem_Ioc]; omega
  rw [h]
  exact TwinH2.ReciprocalWeil.gcd_mean_Ioc hv.ne' N

#print axioms determinant_sqrt_gcd
#print axioms gcd_row_Icc

end TwinH2.BFISection8
