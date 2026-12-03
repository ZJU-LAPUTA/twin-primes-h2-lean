import H2QCommonPrimitiveBounds
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean

/-! Finite conductor lifting with the crucial gcd(d,h)/h retained.
All estimates are unconditional arithmetic statements. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem totient_real_product (n : ℕ) :
    (n.totient:ℝ) = (n:ℝ) * ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
  have h := congrArg (algebraMap ℚ ℝ) (Nat.totient_eq_mul_prod_factors n)
  simpa using h

/-- The totient ratio decreases upon adjoining prime divisors. -/
theorem common_totient_mul_le (u v : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ((u*v).totient:ℝ) ≤ (u:ℝ)*v.totient := by
  have hsub : v.primeFactors ⊆ (u*v).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_left v u) (Nat.mul_pos hu hv).ne'
  have hp :
      (∏ p ∈ (u*v).primeFactors, (1-(p:ℝ)⁻¹)) ≤
        ∏ p ∈ v.primeFactors, (1-(p:ℝ)⁻¹) := by
    apply Finset.prod_le_prod_of_subset_of_le_one hsub
    · intro p hp
      have hp1 : (1:ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
      have hi : (p:ℝ)⁻¹ ≤ 1 := by
        simpa only [one_div,inv_one] using
          one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp1
      linarith
    · intro p hp hpnot
      have : 0 ≤ (p:ℝ)⁻¹ := by positivity
      linarith
  rw [totient_real_product (u*v),totient_real_product v,Nat.cast_mul]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (u:ℝ)*v)

/-- The exact factor u/h is retained; no coprimality between h,u,v is assumed. -/
theorem common_totient_lift_weight {h u v : ℕ}
    (hh : 0 < h) (hu : 0 < u) (hv : 0 < v) :
    1/((h*v).totient:ℝ) ≤
      ((h:ℝ)/h.totient) * ((u:ℝ)/h) / (u*v).totient := by
  have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
  have hhφ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have huvφ : 0 < ((u*v).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hu hv)
  have hhvφ : 0 < ((h*v).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hh hv)
  have hsuper : (h.totient:ℝ)*v.totient ≤ (h*v).totient := by
    exact_mod_cast Nat.totient_super_multiplicative h v
  have hkey : (h.totient:ℝ)*(u*v).totient ≤ (u:ℝ)*(h*v).totient := by
    calc
      _ ≤ (h.totient:ℝ)*((u:ℝ)*v.totient) :=
        mul_le_mul_of_nonneg_left (common_totient_mul_le u v hu hv) hhφ.le
      _ = (u:ℝ)*((h.totient:ℝ)*v.totient) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsuper (Nat.cast_nonneg u)
  calc
    _ ≤ (u:ℝ)/((h.totient:ℝ)*(u*v).totient) := by
      apply (div_le_div_iff₀ hhvφ (mul_pos hhφ huvφ)).2
      simpa only [one_mul] using hkey
    _ = _ := by field_simp [hhR.ne'] <;> ring

/-- Cancellation inside a common-u family leaves only the v-divisibility condition. -/
theorem common_conductor_divisibility {u v w q : ℕ}
    (hu : 0 < u) (hcop : v.Coprime w) :
    u*v ∣ (u*w)*q ↔ v ∣ q := by
  constructor
  · rintro ⟨k,hk⟩
    have he : v*k = w*q := Nat.eq_of_mul_eq_mul_left hu (by
      simpa only [mul_assoc] using hk.symm)
    exact hcop.dvd_of_dvd_mul_left ⟨k,he.symm⟩
  · rintro ⟨k,rfl⟩
    exact ⟨w*k,by ring⟩

theorem common_gcd_conductor_divisibility {d h q : ℕ}
    (hd : 0 < d) (hh : 0 < h) :
    d ∣ h*q ↔ d/(d.gcd h) ∣ q := by
  have hu : 0 < d.gcd h := Nat.gcd_pos_of_pos_left h hd
  have hdEq : (d.gcd h)*(d/(d.gcd h)) = d :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hhEq : (d.gcd h)*(h/(d.gcd h)) = h :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d h)
  have hcop : (d/(d.gcd h)).Coprime (h/(d.gcd h)) :=
    Nat.coprime_div_gcd_div_gcd hu
  have hhiff := common_conductor_divisibility (q:=q) hu hcop
  simpa only [hdEq,hhEq] using hhiff

noncomputable def commonConductorWeight (h R d : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 R).filter (fun q => d ∣ h*q), 1/((h*q).totient:ℝ)

/-- Exact fibres, including the empty range d/gcd(d,h)>R. -/
theorem commonConductorWeight_eq (h R d : ℕ) (hh : 0 < h) (hd : 0 < d) :
    commonConductorWeight h R d =
      ∑ t ∈ Icc 1 (R/(d/(d.gcd h))),
        1/((h*(d/(d.gcd h))*t).totient:ℝ) := by
  let v := d/(d.gcd h)
  have hu : 0 < d.gcd h := Nat.gcd_pos_of_pos_left h hd
  have hv : 0 < v := Nat.div_pos
    (Nat.le_of_dvd hd (Nat.gcd_dvd_left d h)) hu
  unfold commonConductorWeight
  symm
  refine Finset.sum_bij (fun t _ => v*t) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := mem_Icc.mp ht
    apply mem_filter.mpr
    constructor
    · exact mem_Icc.mpr ⟨Nat.mul_pos hv ht'.1,
        (Nat.mul_le_mul_left v ht'.2).trans (Nat.mul_div_le R v)⟩
    · exact (common_gcd_conductor_divisibility hd hh).2 (dvd_mul_right v t)
  · intro t₁ ht₁ t₂ ht₂ ht
    exact Nat.eq_of_mul_eq_mul_left hv ht
  · intro q hq
    obtain ⟨hq,hdq⟩ := mem_filter.mp hq
    have hvq : v ∣ q := (common_gcd_conductor_divisibility hd hh).1 hdq
    refine ⟨q/v,mem_Icc.mpr ⟨?_,?_⟩,Nat.mul_div_cancel' hvq⟩
    · exact Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hq).1 hvq) hv
    · exact Nat.div_le_div_right (mem_Icc.mp hq).2
  · intro t ht
    simp only [v,mul_assoc]

/-- A previously proved divisor-mean bound gives the finite reciprocal-totient mean. -/
theorem common_inv_totient_sum_le (R : ℕ) (hR : 1 ≤ R) :
    (∑ t ∈ Icc 1 R, 1/(t.totient:ℝ)) ≤ (1+Real.log R)^2 := by
  have h := sum_fouvryTau_div_totient_le_real 1 (x:=(R:ℝ))
    (by exact_mod_cast hR)
  have hi : Ioc 0 R = Icc 1 R := by
    ext n
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [Nat.floor_natCast,hi] at h
  have he : (∑ t ∈ Icc 1 R, (fouvryTau 1 t:ℝ)/(t.totient:ℝ)) =
      ∑ t ∈ Icc 1 R, 1/(t.totient:ℝ) := by
    apply sum_congr rfl
    intro t ht
    rw [fouvryTau_order_one (Nat.ne_of_gt (mem_Icc.mp ht).1),Nat.cast_one]
  simpa only [he,Nat.mul_one] using h

/-- The lifting estimate retaining gcd(d,h)/h, valid for every positive conductor. -/
theorem commonConductorWeight_le {h R d : ℕ}
    (hh : 0 < h) (hR : 1 ≤ R) (hd : 0 < d) :
    commonConductorWeight h R d ≤
      (1+Real.log R)^2 * ((h:ℝ)/h.totient) *
        ((d.gcd h:ℕ):ℝ)/(h:ℝ)/(d.totient:ℝ) := by
  let u := d.gcd h
  let v := d/u
  have hu : 0 < u := Nat.gcd_pos_of_pos_left h hd
  have hv : 0 < v := Nat.div_pos
    (Nat.le_of_dvd hd (Nat.gcd_dvd_left d h)) hu
  have hdEq : u*v = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d h)
  have hphi : 0 < ((h*v).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hh hv)
  have hmean : (∑ t ∈ Icc 1 (R/v), 1/(t.totient:ℝ)) ≤ (1+Real.log R)^2 := by
    calc
      _ ≤ ∑ t ∈ Icc 1 R, 1/(t.totient:ℝ) :=
        sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right (Nat.div_le_self R v)) (fun _ _ _ => by positivity)
      _ ≤ _ := common_inv_totient_sum_le R hR
  have hweight := common_totient_lift_weight hh hu hv
  rw [hdEq] at hweight
  rw [commonConductorWeight_eq h R d hh hd]
  change (∑ t ∈ Icc 1 (R/v), 1/((h*v*t).totient:ℝ)) ≤ _
  calc
    _ ≤ ∑ t ∈ Icc 1 (R/v), (1/((h*v).totient:ℝ))*(1/(t.totient:ℝ)) := by
      apply sum_le_sum
      intro t ht
      have htφ : 0 < (t.totient:ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp ht).1
      have hm : ((h*v).totient:ℝ)*t.totient ≤ (h*v*t).totient := by
        exact_mod_cast Nat.totient_super_multiplicative (h*v) t
      calc
        _ ≤ 1/(((h*v).totient:ℝ)*t.totient) :=
          one_div_le_one_div_of_le (mul_pos hphi htφ) hm
        _ = _ := by ring
    _ = (1/((h*v).totient:ℝ)) *
        ∑ t ∈ Icc 1 (R/v), 1/(t.totient:ℝ) := (mul_sum _ _ _).symm
    _ ≤ (1/((h*v).totient:ℝ))*(1+Real.log R)^2 :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ ≤ (((h:ℝ)/h.totient)*((u:ℝ)/h)/(d.totient:ℝ))*(1+Real.log R)^2 :=
      mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
    _ = _ := by dsimp [u]; ring

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_totient_lift_weight
#print axioms TwinH2.CommonModulusLS.common_gcd_conductor_divisibility
#print axioms TwinH2.CommonModulusLS.commonConductorWeight_le
