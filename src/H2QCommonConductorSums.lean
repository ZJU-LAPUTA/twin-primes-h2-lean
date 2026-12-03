import H2QCommonConductor

/-! Exact common-q conductor regrouping and its finite outer harmonic budget.
The nonnegative energy may already contain any fixed conductor cutoff. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2500000

namespace TwinH2.CommonModulusLS

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable def commonConductorCarrier (h R : ℕ) : Finset ℕ :=
  (Icc 1 (h*R)).filter (fun d => d/(d.gcd h) ≤ R)

theorem common_divisors_carrier {h R q : ℕ} (hh : 0 < h)
    (hq : q ∈ Icc 1 R) :
    (h*q).divisors = (commonConductorCarrier h R).filter (fun d => d ∣ h*q) := by
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hhq : 0 < h*q := Nat.mul_pos hh hq0
  ext d
  simp only [mem_filter,commonConductorCarrier,Nat.mem_divisors,mem_Icc]
  constructor
  · rintro ⟨hdvd,hnz⟩
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hdvd hhq
    have hdmax : d ≤ h*R := (Nat.le_of_dvd hhq hdvd).trans
      (Nat.mul_le_mul_left h (mem_Icc.mp hq).2)
    have hvq : d/(d.gcd h) ∣ q :=
      (common_gcd_conductor_divisibility hd hh).1 hdvd
    exact ⟨⟨⟨hd,hdmax⟩,(Nat.le_of_dvd hq0 hvq).trans (mem_Icc.mp hq).2⟩,hdvd⟩
  · rintro ⟨_,hdvd⟩
    exact ⟨hdvd,hhq.ne'⟩

/-- The actual level/primitive-conductor double sum is exactly regrouped. -/
theorem common_conductor_sum_eq (h R : ℕ) (hh : 0 < h) (E : ℕ → ℝ) :
    (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
      ∑ d ∈ (h*q).divisors, E d) =
    ∑ d ∈ commonConductorCarrier h R, E d * commonConductorWeight h R d := by
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ d ∈ commonConductorCarrier h R,
        if d ∣ h*q then E d*(1/((h*q).totient:ℝ)) else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [common_divisors_carrier hh hq,sum_filter,mul_sum]
      apply sum_congr rfl
      intro d hd
      split_ifs <;> ring
    _ = ∑ d ∈ commonConductorCarrier h R, ∑ q ∈ Icc 1 R,
        if d ∣ h*q then E d*(1/((h*q).totient:ℝ)) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      unfold commonConductorWeight
      rw [sum_filter,mul_sum]
      apply sum_congr rfl
      intro q hq
      split_ifs <;> ring

/-- The injective map d ↦ (gcd(d,h),d/gcd(d,h)) lands in u|h, 1≤v≤R. -/
theorem common_conductor_reindex_le (h R : ℕ) (hh : 0 < h)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) :
    (∑ d ∈ commonConductorCarrier h R,
      ((d.gcd h:ℕ):ℝ)/(h:ℝ) * (E d/(d.totient:ℝ))) ≤
    ∑ u ∈ h.divisors, ((u:ℝ)/h) *
      ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ) := by
  let f : ℕ → ℕ × ℕ := fun d => (d.gcd h,d/(d.gcd h))
  have hf (d : ℕ) : (f d).1*(f d).2 = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hinj : ∀ d₁ ∈ commonConductorCarrier h R,
      ∀ d₂ ∈ commonConductorCarrier h R, f d₁ = f d₂ → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ he
    have hp := congrArg (fun p : ℕ × ℕ => p.1*p.2) he
    simpa only [hf] using hp
  have hsub : (commonConductorCarrier h R).image f ⊆ h.divisors ×ˢ Icc 1 R := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨hd,hdR⟩ := mem_filter.mp hd
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hu : 0 < d.gcd h := Nat.gcd_pos_of_pos_left h hd0
    apply mem_product.mpr
    constructor
    · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d h,hh.ne'⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos
        (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d h)) hu,hdR⟩
  calc
    _ = ∑ p ∈ (commonConductorCarrier h R).image f,
        ((p.1:ℝ)/h)*(E (p.1*p.2)/((p.1*p.2).totient:ℝ)) := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro d hd
      simp only [hf]
      rfl
    _ ≤ ∑ p ∈ h.divisors ×ˢ Icc 1 R,
        ((p.1:ℝ)/h)*(E (p.1*p.2)/((p.1*p.2).totient:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        mul_nonneg (by positivity) (div_nonneg (hE _) (Nat.cast_nonneg _)))
    _ = _ := by
      rw [sum_product]
      apply sum_congr rfl
      intro u hu
      rw [mul_sum]

/-- The common-q conductor lifting bound, retaining the divisor weight u/h. -/
theorem common_conductor_sum_le (h R : ℕ) (hh : 0 < h) (hR : 1 ≤ R)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) :
    (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
      ∑ d ∈ (h*q).divisors, E d) ≤
    (1+Real.log R)^2 * ((h:ℝ)/h.totient) *
      ∑ u ∈ h.divisors, ((u:ℝ)/h) *
        ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ) := by
  calc
    _ = ∑ d ∈ commonConductorCarrier h R, E d * commonConductorWeight h R d :=
      common_conductor_sum_eq h R hh E
    _ ≤ ∑ d ∈ commonConductorCarrier h R, E d *
        ((1+Real.log R)^2*((h:ℝ)/h.totient)*((d.gcd h:ℕ):ℝ)/(h:ℝ)/(d.totient:ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      exact mul_le_mul_of_nonneg_left (commonConductorWeight_le hh hR hd0) (hE d)
    _ = (1+Real.log R)^2*((h:ℝ)/h.totient) *
        ∑ d ∈ commonConductorCarrier h R, ((d.gcd h:ℕ):ℝ)/(h:ℝ) *
          (E d/(d.totient:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d hd
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (common_conductor_reindex_le h R hh E hE) (by positivity)

/-- The remaining outer divisor weight has only a fourth power of a logarithm. -/
theorem common_outer_weight_le (S : ℕ) (hS : 1 ≤ S) :
    (∑ h ∈ Icc 1 S, (1/(h:ℝ))*((h:ℝ)/h.totient) *
      ∑ u ∈ h.divisors, (u:ℝ)/h) ≤ (1+Real.log S)^4 := by
  have hpoint (h : ℕ) (hh : 0 < h) :
      (1/(h:ℝ))*((h:ℝ)/h.totient)*(∑ u ∈ h.divisors, (u:ℝ)/h) ≤
        (fouvryTau 4 h:ℝ)/h := by
    have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
    have hphi : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
    have hsum : (∑ u ∈ h.divisors, (u:ℝ)/h) ≤ (h.divisors.card:ℝ) := by
      calc
        _ ≤ ∑ _u ∈ h.divisors, (1:ℝ) := by
          apply sum_le_sum
          intro u hu
          apply (div_le_one hhR).2
          exact_mod_cast Nat.le_of_dvd hh (Nat.dvd_of_mem_divisors hu)
        _ = _ := by simp
    have hratio : (h:ℝ)/(h.totient:ℝ) ≤ (h.divisors.card:ℝ) := by
      apply (div_le_iff₀ hphi).2
      have hhNat := le_totient_mul_fouvryTau_two h
      rw [fouvryTau_two] at hhNat
      exact_mod_cast (by simpa only [Nat.mul_comm] using hhNat)
    have hsq : (h.divisors.card:ℝ)^2 ≤ (fouvryTau 4 h:ℝ) := by
      have ht := fouvryTau_sq_le 2 h
      norm_num only [fouvryTau_two] at ht
      exact_mod_cast ht
    calc
      _ ≤ (1/(h:ℝ))*(h.divisors.card:ℝ)*(h.divisors.card:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity))
          hsum (by positivity) (by positivity)
      _ = (h.divisors.card:ℝ)^2/h := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hsq (Nat.cast_nonneg h)
  calc
    _ ≤ ∑ h ∈ Icc 1 S, (fouvryTau 4 h:ℝ)/h :=
      sum_le_sum (fun h hh => hpoint h (mem_Icc.mp hh).1)
    _ ≤ _ := by
      have h := sum_fouvryTau_div_le_real 4 (x:=(S:ℝ)) (by exact_mod_cast hS)
      have hi : Ioc 0 S = Icc 1 S := by
        ext n
        simp only [mem_Ioc,mem_Icc]
        omega
      simpa only [Nat.floor_natCast,hi] using h

/-- A uniform common-u primitive-conductor budget pays the whole outer h-sum.
This is a finite arithmetic implication; no distribution assertion is introduced. -/
theorem common_conductor_outer_budget (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ h ∈ Icc 1 S, ∀ u ∈ h.divisors,
      (∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ)) ≤ B) :
    (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
      ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, E d) ≤
      (1+Real.log R)^2 * B * (1+Real.log S)^4 := by
  have hpoint (h : ℕ) (hh : h ∈ Icc 1 S) :
      (1/(h:ℝ)) *
        (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) * ∑ d ∈ (h*q).divisors, E d) ≤
      ((1+Real.log R)^2*B) *
        ((1/(h:ℝ))*((h:ℝ)/h.totient) * ∑ u ∈ h.divisors, (u:ℝ)/h) := by
    have hb : (∑ u ∈ h.divisors, ((u:ℝ)/h) *
        ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ)) ≤
        (∑ u ∈ h.divisors, (u:ℝ)/h)*B := by
      rw [sum_mul]
      exact sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left
        (hblock h hh u hu) (by positivity))
    calc
      _ ≤ (1/(h:ℝ))*((1+Real.log R)^2*((h:ℝ)/h.totient) *
          ∑ u ∈ h.divisors, ((u:ℝ)/h) *
            ∑ v ∈ Icc 1 R, E (u*v)/((u*v).totient:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (common_conductor_sum_le h R (mem_Icc.mp hh).1 hR E hE) (by positivity)
      _ ≤ (1/(h:ℝ))*((1+Real.log R)^2*((h:ℝ)/h.totient) *
          ((∑ u ∈ h.divisors, (u:ℝ)/h)*B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
          (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ h ∈ Icc 1 S, ((1+Real.log R)^2*B) *
        ((1/(h:ℝ))*((h:ℝ)/h.totient) * ∑ u ∈ h.divisors, (u:ℝ)/h) :=
      sum_le_sum hpoint
    _ = ((1+Real.log R)^2*B) *
        ∑ h ∈ Icc 1 S, (1/(h:ℝ))*((h:ℝ)/h.totient) *
          ∑ u ∈ h.divisors, (u:ℝ)/h := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (common_outer_weight_le S hS) (by positivity)

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_conductor_sum_le
#print axioms TwinH2.CommonModulusLS.common_outer_weight_le
#print axioms TwinH2.CommonModulusLS.common_conductor_outer_budget
