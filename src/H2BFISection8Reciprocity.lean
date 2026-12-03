import H2BFISection8Definitions
import H2LinnikPhaseMoment

/-! Reciprocity for the actual phase with modulus c and inverse of d*z.
The residual factor is explicit, also at modulus one and at non-units. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.MaynardW4
namespace TwinH2.BFISection8

private theorem char_ratio (c : ℕ) [NeZero c] (y b : ℤ) :
    ZMod.stdAddChar ((y : ZMod c)*(b : ZMod c)) =
      fourier y (((b : ℝ)/c : ℝ) : UnitAddCircle) := by
  rw [← Int.cast_mul,ZMod.stdAddChar_coe,fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem phase_invalid (c z d : ℕ) (y : ℤ) (hc : 0 < c) (hn : ¬c.Coprime (d*z)) :
    phase c z y d = 0 := by
  have : NeZero c := ⟨hc.ne'⟩
  by_cases hz : c.Coprime z
  · have hd : ¬IsUnit (d : ZMod c) :=
      fun h => hn (((ZMod.isUnit_iff_coprime d c).mp h).symm.mul_right hz)
    simp only [phase,dif_neg hc.ne',if_pos hz,reciprocalPhase,Int.cast_natCast,if_neg hd]
  · simp only [phase,dif_neg hc.ne',if_neg hz]

def archPhase (c m : ℕ) (y : ℤ) : ℂ :=
  fourier y ((1/((c : ℝ)*m) : ℝ) : UnitAddCircle)

theorem phase_flip (c d z : ℕ) (y : ℤ) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) :
    phase c z y d = archPhase c (d*z) y * phase (d*z) 1 (-y) c := by
  let m := d*z
  have hm : 0 < m := Nat.mul_pos hd hz
  have : NeZero c := ⟨hc.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  change phase c z y d = archPhase c m y * phase m 1 (-y) c
  by_cases hu : c.Coprime m
  · have hu' : c.Coprime d ∧ c.Coprime z := Nat.coprime_mul_iff_right.mp hu
    have hdU : IsUnit ((d : ℤ) : ZMod c) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime d c).mpr hu'.1.symm
    have hcU : IsUnit ((c : ℤ) : ZMod m) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime c m).mpr hu
    have bez : (c : ℤ)*c.gcdA m+(m : ℤ)*c.gcdB m = 1 := by
      simpa only [hu.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab c m).symm
    have ib : ((d : ZMod c)*z)⁻¹ = (c.gcdB m : ZMod c) := by
      apply ZMod.inv_eq_of_mul_eq_one
      simpa only [m,Nat.cast_mul] using TwinH2.ReciprocalWeil.bezout_residue_inverse c m hu
    have ia : (c : ZMod m)⁻¹ = (c.gcdA m : ZMod m) := by
      apply ZMod.inv_eq_of_mul_eq_one
      have h := congrArg (fun t : ℤ => (t : ZMod m)) bez
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,add_zero,Int.cast_one] using h
    rw [phase_eq_inverse c z y d hu'.2 hdU,phase_eq_inverse m 1 (-y) c (Nat.coprime_one_right m) hcU]
    simp only [Int.cast_natCast,Nat.cast_one,mul_one,ib,ia,char_ratio,archPhase,fourier_coe_apply]
    rw [← Complex.exp_add]
    congr 1
    have beC : (c : ℂ)*(c.gcdA m : ℂ)+(m : ℂ)*(c.gcdB m : ℂ)=1 := by exact_mod_cast bez
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hc',hm']
    linear_combination (y : ℂ)*beC
  · have hr : ¬m.Coprime (c*1) := by simpa only [mul_one,Nat.coprime_comm] using hu
    rw [phase_invalid c z d y hc hu,phase_invalid m 1 c (-y) hm hr,mul_zero]

theorem phase_flip_error (c d z : ℕ) (y : ℤ) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) :
    ‖phase c z y d - phase (d*z) 1 (-y) c‖ ≤
      2*π*(y.natAbs : ℝ)/((c : ℝ)*d*z) := by
  rw [phase_flip c d z y hc hd hz,← sub_one_mul,norm_mul]
  have hh := TwinH2.Linnik.fourier_linear_phase_sub_one y (1/((c : ℝ)*(d*z : ℕ)))
  have hA : ‖archPhase c (d*z) y-1‖ ≤ 2*π*(y.natAbs : ℝ)/((c : ℝ)*d*z) := by
    change ‖fourier y _-1‖ ≤ _
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
    rw [abs_of_nonneg (show 0 ≤ 1/((c : ℝ)*(d*z : ℕ)) by positivity)] at hh
    apply hh.trans_eq
    simp only [Int.cast_natCast,Nat.cast_mul]
    ring
  simpa only [mul_one] using mul_le_mul hA (phase_norm_le ..) (norm_nonneg _) (by positivity)

#print axioms phase_flip
#print axioms phase_flip_error
end TwinH2.BFISection8
