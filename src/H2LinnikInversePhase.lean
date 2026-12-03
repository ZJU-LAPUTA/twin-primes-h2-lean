import H2LinnikCRT
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWPhaseThreeFactor

/-!
# The actual inverse-fraction phase on a specified coprime layer

This is an exact identity for the common-q CRT residue. The coprimality
conditions below are explicit layer restrictions; no assertion is made that
they hold for all original tuples or that the complementary layers are small.
The smooth residual phase is retained. Both signs of ell and h are allowed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

theorem common_modulus_reciprocal_phase
    {q r1 r2 n1 n2 : ℕ} (hq : 0 < q) (hr1 : 0 < r1)
    (hr2 : 0 < r2) (hn1 : 0 < n1) (b ell : ℤ)
    (hA : (q*r1).Coprime (n1*r2)) (hV : (n2*r1).Coprime (n1*r2))
    (h1 : Int.ModEq (q*r1:ℕ) (b*n1) 2)
    (h2 : Int.ModEq (q*r2:ℕ) (b*n2) 2)
    (hdiff : (n2:ℤ)-n1=(q:ℤ)*ell) :
    (((b:ℝ)/((q:ℝ)*r1*r2):ℝ):UnitAddCircle) =
      (((2:ℝ)/((n1:ℝ)*q*r1*r2):ℝ):UnitAddCircle) +
      (((-2:ℝ)*(ell:ℝ)*(wPhaseInverse (n2*r1) (n1*r2):ℝ)/
        ((n1:ℝ)*r2):ℝ):UnitAddCircle) := by
  let C := wPhaseInverse (n2*r1) (n1*r2)
  let Z : ℤ := 2-2*q*ell*r1*C
  have hC : Int.ModEq (n1*r2:ℕ) ((n2:ℤ)*r1*C) 1 := by
    simpa only [Nat.cast_mul] using wPhaseInverse_spec hV
  obtain ⟨z1,hz1⟩ := h1.dvd
  obtain ⟨z2,hz2⟩ := h2.dvd
  obtain ⟨zC,hzC⟩ := hC.dvd
  have heA : Int.ModEq (q*r1:ℕ) (b*n1) Z := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨z1-2*ell*C,?_⟩
    dsimp [Z]
    push_cast at hz1 ⊢
    linear_combination hz1
  have heT : Int.ModEq (n1*r2:ℕ) (b*n1) Z := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(2-b*n1)*zC+q*r1*C*z2,?_⟩
    dsimp [Z]
    push_cast at hz2 hzC ⊢
    linear_combination (2-b*(n1:ℤ))*hzC + (n1:ℤ)*r1*C*hz2 + 2*r1*C*hdiff
  have hAc : (((q*r1:ℕ):ℤ).natAbs).Coprime (((n1*r2:ℕ):ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hA
  have he := (Int.modEq_and_modEq_iff_modEq_mul hAc).mp ⟨heA,heT⟩
  have he' : Int.ModEq ((q*r1)*(n1*r2):ℕ) (b*n1) Z := by
    simpa only [Nat.cast_mul] using he
  have hp := wPhase_circle_eq_of_modEq
    (Nat.mul_pos (Nat.mul_pos hq hr1) (Nat.mul_pos hn1 hr2)) he'
  have hqR : (q:ℝ) ≠ 0 := by positivity
  have hr1R : (r1:ℝ) ≠ 0 := by positivity
  have hr2R : (r2:ℝ) ≠ 0 := by positivity
  have hn1R : (n1:ℝ) ≠ 0 := by positivity
  have hleft : ((b*(n1:ℤ):ℤ):ℝ)/(((q*r1)*(n1*r2):ℕ):ℝ) =
      (b:ℝ)/((q:ℝ)*r1*r2) := by
    push_cast
    field_simp
  have hright : (Z:ℝ)/(((q*r1)*(n1*r2):ℕ):ℝ) =
      (2:ℝ)/((n1:ℝ)*q*r1*r2)+(-2:ℝ)*(ell:ℝ)*(C:ℝ)/((n1:ℝ)*r2) := by
    dsimp [Z]
    push_cast
    field_simp
    ring
  rw [hleft,hright,AddCircle.coe_add] at hp
  exact hp

/-- The reciprocal identity for the very residue used by the Poisson module. -/
theorem productCRTResidue_common_phase
    {q r1 r2 n1 n2 : ℕ} (hq : 0 < q) (hr1 : 0 < r1)
    (hr2 : 0 < r2) (hn1 : 0 < n1) (ell : ℤ)
    (hA : (q*r1).Coprime (n1*r2)) (hV : (n2*r1).Coprime (n1*r2))
    (hc : crtCompatible (q*r1) (q*r2) n1 n2)
    (hdiff : (n2:ℤ)-n1=(q:ℤ)*ell) :
    (((TwinH2.Linnik.productCRTResidue (q*r1) (q*r2) n1 n2:ℝ)/
      ((q*r1).lcm (q*r2):ℝ):ℝ):UnitAddCircle) =
      (((2:ℝ)/((n1:ℝ)*q*r1*r2):ℝ):UnitAddCircle) +
      (((-2:ℝ)*(ell:ℝ)*(wPhaseInverse (n2*r1) (n1*r2):ℝ)/
        ((n1:ℝ)*r2):ℝ):UnitAddCircle) := by
  have hrr : r1.Coprime r2 :=
    (hA.of_dvd_left (dvd_mul_left r1 q)).of_dvd_right (dvd_mul_left r2 n1)
  have hL : (q*r1).lcm (q*r2)=q*r1*r2 := by
    rw [Nat.lcm_mul_left,hrr.lcm_eq_mul]
    ring
  let b := TwinH2.Linnik.productCRTResidue (q*r1) (q*r2) n1 n2
  have hb := (TwinH2.Linnik.productCRTResidue_spec hc b).mpr (Int.ModEq.refl _)
  rw [hL]
  push_cast
  exact common_modulus_reciprocal_phase hq hr1 hr2 hn1 b ell hA hV hb.1 hb.2 hdiff

/-- The finite Fourier frequency preserves the smooth phase factor. -/
theorem productCRTResidue_common_fourier
    {q r1 r2 n1 n2 : ℕ} (hq : 0 < q) (hr1 : 0 < r1)
    (hr2 : 0 < r2) (hn1 : 0 < n1) (ell h : ℤ)
    (hA : (q*r1).Coprime (n1*r2)) (hV : (n2*r1).Coprime (n1*r2))
    (hc : crtCompatible (q*r1) (q*r2) n1 n2)
    (hdiff : (n2:ℤ)-n1=(q:ℤ)*ell) :
    fourier h (((TwinH2.Linnik.productCRTResidue (q*r1) (q*r2) n1 n2:ℝ)/
      ((q*r1).lcm (q*r2):ℝ):ℝ):UnitAddCircle) =
      fourier h (((2:ℝ)/((n1:ℝ)*q*r1*r2):ℝ):UnitAddCircle) *
      fourier h (((-2:ℝ)*(ell:ℝ)*(wPhaseInverse (n2*r1) (n1*r2):ℝ)/
        ((n1:ℝ)*r2):ℝ):UnitAddCircle) := by
  rw [productCRTResidue_common_phase hq hr1 hr2 hn1 ell hA hV hc hdiff]
  simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]

#print axioms common_modulus_reciprocal_phase
#print axioms productCRTResidue_common_phase
#print axioms productCRTResidue_common_fourier
end TwinH2.Linnik
