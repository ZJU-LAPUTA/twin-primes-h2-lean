import H2QCommonConductorSums
import H2PrimeConductorEnergy
import BombieriVinogradov.Helpers.DirichletCharacter.PrimitiveNonprincipalCard

/-! Finite low-conductor budget, without an artificial factor R.
The analytic SW input is kept as a pointwise bound to be discharged separately. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open TwinH2.Linnik

noncomputable def commonFinitePrimeEnergy (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ χ ∈ (primitiveCharacters d).erase 1, ‖finitePrimeCharacterSum P d χ‖^2

theorem commonFinitePrimeEnergy_nonneg (P : Finset ℕ) (d : ℕ) :
    0 ≤ commonFinitePrimeEnergy P d := by
  unfold commonFinitePrimeEnergy
  positivity

/-- Real primitive nonprincipal cardinality; no count of conductor lifts is inserted. -/
theorem common_finite_prime_energy_le (P : Finset ℕ) {d : ℕ} (hd : 0 < d) {T : ℝ}
    (hχ : ∀ χ ∈ (primitiveCharacters d).erase 1, ‖finitePrimeCharacterSum P d χ‖ ≤ T) :
    commonFinitePrimeEnergy P d ≤ (d:ℝ)*T^2 := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hc : (((primitiveCharacters d).erase 1).card:ℝ) ≤ d := by
    exact_mod_cast (BombieriVinogradov.DirichletCharacter.card_primitive_nonprincipal_le_totient
      (N:=d)).trans (Nat.totient_le d)
  unfold commonFinitePrimeEnergy
  calc
    _ ≤ ∑ _χ ∈ (primitiveCharacters d).erase 1, T^2 :=
      sum_le_sum (fun χ hh => pow_le_pow_left₀ (norm_nonneg _) (hχ χ hh) 2)
    _ = (((primitiveCharacters d).erase 1).card:ℝ)*T^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg T)

noncomputable def commonLowEnergy (H : ℝ) (E : ℕ → ℝ) (d : ℕ) : ℝ :=
  if (d:ℝ) ≤ H then E d else 0

theorem commonLowEnergy_nonneg {H : ℝ} {E : ℕ → ℝ}
    (hE : ∀ d, 0 ≤ E d) (d : ℕ) : 0 ≤ commonLowEnergy H E d := by
  unfold commonLowEnergy
  split_ifs
  · exact hE d
  · rfl

/-- The coarse H²K conductor sum suffices, including an empty divisor carrier. -/
theorem common_low_divisor_sum_le (G : ℕ) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d)
    (hpoint : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (∑ d ∈ G.divisors, commonLowEnergy H E d) ≤ H^2*K := by
  have hsub : G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H) ⊆ Icc 1 ⌊H⌋₊ := by
    intro d hd
    obtain ⟨hd,hHd⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hHd⟩
  calc
    _ = ∑ d ∈ G.divisors.filter (fun d : ℕ => (d:ℝ) ≤ H), E d := by
      rw [sum_filter]
      rfl
    _ ≤ ∑ d ∈ Icc 1 ⌊H⌋₊, E d :=
      sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hE d)
    _ ≤ ∑ _d ∈ Icc 1 ⌊H⌋₊, H*K := by
      apply sum_le_sum
      intro d hd
      have hdH : (d:ℝ) ≤ H :=
        (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (Nat.floor_le hH)
      exact (hpoint d (mem_Icc.mp hd).1 hdH).trans
        (mul_le_mul_of_nonneg_right hdH hK)
    _ = (⌊H⌋₊:ℝ)*(H*K) := by simp
    _ ≤ H*(H*K) := mul_le_mul_of_nonneg_right (Nat.floor_le hH) (mul_nonneg hH hK)
    _ = _ := by ring

theorem common_inv_totient_mul_le {h q : ℕ} (hh : 0 < h) (hq : 0 < q) :
    1/((h*q).totient:ℝ) ≤ (1/(h.totient:ℝ))*(1/(q.totient:ℝ)) := by
  have hhφ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hqφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ : (h.totient:ℝ)*q.totient ≤ (h*q).totient := by
    exact_mod_cast Nat.totient_super_multiplicative h q
  calc
    _ ≤ 1/((h.totient:ℝ)*q.totient) :=
      one_div_le_one_div_of_le (mul_pos hhφ hqφ) hφ
    _ = _ := by ring

theorem common_inv_totient_multiple_sum (h R : ℕ) (hh : 0 < h) (hR : 1 ≤ R) :
    (∑ q ∈ Icc 1 R, 1/((h*q).totient:ℝ)) ≤
      (1+Real.log R)^2/(h.totient:ℝ) := by
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (1/(h.totient:ℝ))*(1/(q.totient:ℝ)) :=
      sum_le_sum (fun q hq => common_inv_totient_mul_le hh (mem_Icc.mp hq).1)
    _ = (1/(h.totient:ℝ))*(∑ q ∈ Icc 1 R, 1/(q.totient:ℝ)) := (mul_sum _ _ _).symm
    _ ≤ (1/(h.totient:ℝ))*(1+Real.log R)^2 :=
      mul_le_mul_of_nonneg_left (common_inv_totient_sum_le R hR) (by positivity)
    _ = _ := by ring

theorem common_harmonic_sum_le (S : ℕ) :
    (∑ h ∈ Icc 1 S, 1/(h:ℝ)) ≤ 1+Real.log S := by
  simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log S

/-- Low primitive conductors pay H²K times five logarithmic factors in total. -/
theorem common_low_conductor_outer (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K)
    (E : ℕ → ℝ) (hE : ∀ d, 0 ≤ E d)
    (hpoint : ∀ d : ℕ, 0 < d → (d:ℝ) ≤ H → E d ≤ (d:ℝ)*K) :
    (1+Real.log S)^2 *
      (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
        ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
          ∑ d ∈ (h*q).divisors, commonLowEnergy H E d) ≤
      H^2*K*(1+Real.log R)^2*(1+Real.log S)^3 := by
  have hinner (h : ℕ) (hh : 0 < h) :
      (∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, commonLowEnergy H E d) ≤ H^2*K*(1+Real.log R)^2 := by
    have hφ : 0 < (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
    have hφ1 : 1 ≤ (h.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
    have hmean : (∑ q ∈ Icc 1 R, 1/((h*q).totient:ℝ)) ≤ (1+Real.log R)^2 := by
      apply (common_inv_totient_multiple_sum h R hh hR).trans
      apply (div_le_iff₀ hφ).2
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hφ1 (sq_nonneg (1+Real.log R))
    calc
      _ ≤ ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ))*(H^2*K) :=
        sum_le_sum (fun q hq => mul_le_mul_of_nonneg_left
          (common_low_divisor_sum_le (h*q) hH hK E hE hpoint) (by positivity))
      _ = (H^2*K)*(∑ q ∈ Icc 1 R, 1/((h*q).totient:ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean (by positivity)
  have hsum :
      (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
        ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
          ∑ d ∈ (h*q).divisors, commonLowEnergy H E d) ≤
      (H^2*K*(1+Real.log R)^2)*(1+Real.log S) := by
    calc
      _ ≤ ∑ h ∈ Icc 1 S, (1/(h:ℝ))*(H^2*K*(1+Real.log R)^2) :=
        sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left
          (hinner h (mem_Icc.mp hh).1) (by positivity))
      _ = (H^2*K*(1+Real.log R)^2)*(∑ h ∈ Icc 1 S, 1/(h:ℝ)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro h hh
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (common_harmonic_sum_le S) (by positivity)
  calc
    _ ≤ (1+Real.log S)^2*((H^2*K*(1+Real.log R)^2)*(1+Real.log S)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_finite_prime_energy_le
#print axioms TwinH2.CommonModulusLS.common_low_conductor_outer
