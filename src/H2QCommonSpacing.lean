import BombieriVinogradov.Proof.LargeSieve.CharacterReduction
import AnalyticNumberTheory.LargeSieve.WellSpaced
import Mathlib.Tactic

/-! Common-u reduced fractions have circle spacing 1/(u V^2), not 1/(u^2 V^2).
This finite statement is independent of all distribution hypotheses. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve

private theorem le_distToInt_of_all_int (z δ : ℝ)
    (h : ∀ k : ℤ, δ ≤ |z-(k:ℝ)|) : δ ≤ distToInt z := by
  unfold distToInt
  apply le_min
  · have he : z-(⌊z⌋:ℝ) = Int.fract z := rfl
    simpa only [he,abs_of_nonneg (Int.fract_nonneg z)] using h ⌊z⌋
  · have he : z-((⌊z⌋+1:ℤ):ℝ) = -(1-Int.fract z) := by
      push_cast
      unfold Int.fract
      ring
    simpa only [he,abs_neg,abs_of_nonneg (sub_nonneg.mpr (Int.fract_lt_one z).le)]
      using h (⌊z⌋+1)

/-- Direct integer-numerator proof of the common-denominator saving. -/
theorem common_fraction_spacing {u V v₁ v₂ a₁ a₂ : ℕ}
    (hu : 0 < u) (hV : 0 < V) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₁V : v₁ ≤ V) (hv₂V : v₂ ≤ V)
    (ha₁ : a₁ < u*v₁) (ha₂ : a₂ < u*v₂)
    (hne : (a₁:ℝ)/((u:ℝ)*v₁) ≠ (a₂:ℝ)/((u:ℝ)*v₂)) :
    1/((u:ℝ)*(V:ℝ)^2) ≤
      distToInt ((a₁:ℝ)/((u:ℝ)*v₁)-(a₂:ℝ)/((u:ℝ)*v₂)) := by
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  have hv₁R : 0 < (v₁:ℝ) := by exact_mod_cast hv₁
  have hv₂R : 0 < (v₂:ℝ) := by exact_mod_cast hv₂
  let x : ℝ := (a₁:ℝ)/((u:ℝ)*v₁)
  let y : ℝ := (a₂:ℝ)/((u:ℝ)*v₂)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hx1 : x < 1 := by
    apply (div_lt_one (mul_pos huR hv₁R)).2
    exact_mod_cast ha₁
  have hy1 : y < 1 := by
    apply (div_lt_one (mul_pos huR hv₂R)).2
    exact_mod_cast ha₂
  change 1/((u:ℝ)*(V:ℝ)^2) ≤ distToInt (x-y)
  apply le_distToInt_of_all_int
  intro k
  let z : ℤ := (a₁:ℤ)*v₂-(a₂:ℤ)*v₁-k*u*v₁*v₂
  have he : (x-y-(k:ℝ))*((u:ℝ)*v₁*v₂) = (z:ℝ) := by
    dsimp [x,y,z]
    push_cast
    field_simp [huR.ne',hv₁R.ne',hv₂R.ne'] <;> ring
  have hz : z ≠ 0 := by
    intro hz
    have hxyk : x-y = (k:ℝ) := by
      rw [hz,Int.cast_zero] at he
      have hd : (u:ℝ)*v₁*v₂ ≠ 0 := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd)
    have hklo : (-1:ℝ) < (k:ℝ) := by linarith
    have hkhi : (k:ℝ) < 1 := by linarith
    have hkloI : (-1:ℤ) < k := by exact_mod_cast hklo
    have hkhiI : k < (1:ℤ) := by exact_mod_cast hkhi
    have hk : k = 0 := by omega
    apply hne
    change x = y
    rw [hk,Int.cast_zero] at hxyk
    exact sub_eq_zero.mp hxyk
  have hzabs : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hd : 0 < (u:ℝ)*v₁*v₂ := by positivity
  have hden : (u:ℝ)*v₁*v₂ ≤ (u:ℝ)*(V:ℝ)^2 := by
    have hh₁ : (v₁:ℝ) ≤ V := by exact_mod_cast hv₁V
    have hh₂ : (v₂:ℝ) ≤ V := by exact_mod_cast hv₂V
    calc
      _ = (u:ℝ)*((v₁:ℝ)*v₂) := by ring
      _ ≤ (u:ℝ)*((V:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul hh₁ hh₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _)) huR.le
      _ = _ := by ring
  calc
    _ ≤ 1/((u:ℝ)*v₁*v₂) := one_div_le_one_div_of_le hd hden
    _ ≤ |x-y-(k:ℝ)| := by
      apply (div_le_iff₀ hd).2
      rw [← abs_of_pos hd,← abs_mul,he]
      exact hzabs

noncomputable def commonIndices (u V : ℕ) : Finset (FareyIndex (u*V)) :=
  (fareyIndices (u*V)).filter (fun i => u ∣ i.1.1)

noncomputable def commonPoints (u V : ℕ) : Finset ℝ :=
  (commonIndices u V).image (fun i => (fareyValue i:ℝ))

theorem commonPoints_wellSpaced {u V : ℕ} (hu : 0 < u) (hV : 0 < V) :
    wellSpacedReal (commonPoints u V) (1/((u:ℝ)*(V:ℝ)^2)) := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨v₁,hv₁⟩ := (mem_filter.mp hi).2
  obtain ⟨v₂,hv₂⟩ := (mem_filter.mp hj).2
  have hipos : 0 < i.1.1 := (mem_Icc.mp i.1.2).1
  have hjpos : 0 < j.1.1 := (mem_Icc.mp j.1.2).1
  letI : NeZero i.1.1 := ⟨hipos.ne'⟩
  letI : NeZero j.1.1 := ⟨hjpos.ne'⟩
  have hv₁pos : 0 < v₁ := by
    have h := hipos
    rw [hv₁] at h
    by_contra! hn
    have hz : v₁ = 0 := by omega
    simp [hz] at h
  have hv₂pos : 0 < v₂ := by
    have h := hjpos
    rw [hv₂] at h
    by_contra! hn
    have hz : v₂ = 0 := by omega
    simp [hz] at h
  have hv₁V : v₁ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hiV := (mem_Icc.mp i.1.2).2
    rw [hv₁] at hiV
    omega
  have hv₂V : v₂ ≤ V := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_left h hu
    have hjV := (mem_Icc.mp j.1.2).2
    rw [hv₂] at hjV
    omega
  have hiEq : (fareyValue i:ℝ) = (i.2.val.val:ℝ)/((u:ℝ)*v₁) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₁
  have hjEq : (fareyValue j:ℝ) = (j.2.val.val:ℝ)/((u:ℝ)*v₂) := by
    unfold fareyValue unitFraction
    push_cast
    congr 1
    exact_mod_cast hv₂
  have hai : i.2.val.val < u*v₁ := by rw [← hv₁]; exact ZMod.val_lt _
  have haj : j.2.val.val < u*v₂ := by rw [← hv₂]; exact ZMod.val_lt _
  rw [hiEq,hjEq] at hxy ⊢
  exact common_fraction_spacing hu hV hv₁pos hv₂pos hv₁V hv₂V hai haj hxy

/-- The actual finite additive LS input; the logarithmic loss remains explicit. -/
theorem common_additive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (M : ℤ) (N : ℕ) (a : ℤ → ℂ) :
    (∑ x ∈ commonPoints u V,
      ‖∑ n ∈ Icc (M+1) (M+N), charReal ((n:ℝ)*x)*a n‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Icc (M+1) (M+N), ‖a n‖^2 := by
  apply largeSievePrimal_wellSpaced M N (by positivity)
  exact commonPoints_wellSpaced hu hV

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_fraction_spacing
#print axioms TwinH2.CommonModulusLS.common_additive_large_sieve
