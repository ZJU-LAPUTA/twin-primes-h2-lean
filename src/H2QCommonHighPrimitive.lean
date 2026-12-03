import H2QCommonDyadic

/-! An unconditional finite high-conductor estimate with the common-u LS scale.
The dyadic cover deliberately retains one harmless extra logarithmic factor. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2500000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve

noncomputable def commonPrimitiveEnergy (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2

theorem commonPrimitiveEnergy_nonneg (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonPrimitiveEnergy a M N q := by
  unfold commonPrimitiveEnergy
  positivity

noncomputable def commonHighPrimitiveEnergy (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if H < (q:ℝ) then commonPrimitiveEnergy a M N q else 0

theorem commonHighPrimitiveEnergy_nonneg (H : ℝ)
    (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) :
    0 ≤ commonHighPrimitiveEnergy H a M N q := by
  unfold commonHighPrimitiveEnergy
  split_ifs
  · exact commonPrimitiveEnergy_nonneg a M N q
  · rfl

noncomputable def commonHighCost (u R N : ℕ) (H : ℝ) : ℝ :=
  2*(N:ℝ)^2/H + 4*(N:ℝ)*(R:ℝ)*commonLogCost u R

theorem commonHighCost_nonneg {u R N : ℕ} {H : ℝ}
    (hu : 0 < u) (hR : 0 < R) (hH : 0 < H) :
    0 ≤ commonHighCost u R N H := by
  have hlog := commonLogCost_nonneg hu hR
  unfold commonHighCost
  positivity

theorem commonHighCost_mono_u {u U R N : ℕ} (H : ℝ)
    (hu : 0 < u) (hR : 0 < R) (huU : u ≤ U) :
    commonHighCost u R N H ≤ commonHighCost U R N H := by
  unfold commonHighCost
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (commonLogCost_mono hu hR huU le_rfl) (by positivity))

theorem common_high_dyadic_cell {u R : ℕ} (hu : 0 < u) (hR : 0 < R)
    (H : ℝ) (hH : 0 < H) (a : ℤ → ℂ) (M : ℤ) (N k : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ commonDyadicCell R k,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      commonHighCost u R N H := by
  let V : ℕ := 2^k
  have hV : 0 < V := pow_pos (by norm_num) _
  have huR : 0 < (u:ℝ) := by exact_mod_cast hu
  have hVR : 0 < (V:ℝ) := by exact_mod_cast hV
  by_cases hhas : ∃ v ∈ commonDyadicCell R k, H < ((u*v:ℕ):ℝ)
  · obtain ⟨v,hv,hHv⟩ := hhas
    have hb := common_dyadic_bounds hv
    have hVleR : V ≤ R := hb.2.2
    have hVleRR : (V:ℝ) ≤ R := by exact_mod_cast hVleR
    have hvupper : (v:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast hb.2.1
    have hHden : H ≤ 2*((u:ℝ)*V) := by
      have hmul := mul_le_mul_of_nonneg_left hvupper huR.le
      push_cast at hHv
      nlinarith
    have hfirst : (N:ℝ)^2/((u:ℝ)*V) ≤ 2*(N:ℝ)^2/H := by
      apply (div_le_div_iff₀ (mul_pos huR hVR) hH).2
      nlinarith [mul_le_mul_of_nonneg_left hHden (sq_nonneg (N:ℝ))]
    have hlog := commonLogCost_mono hu hV le_rfl hVleR
    have hlog0 := commonLogCost_nonneg hu hV
    have hsecond : 4*(N:ℝ)*(V:ℝ)*commonLogCost u V ≤
        4*(N:ℝ)*(R:ℝ)*commonLogCost u R :=
      mul_le_mul (mul_le_mul_of_nonneg_left hVleRR (by positivity))
        hlog hlog0 (by positivity)
    calc
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ) :=
        common_dyadic_cell_le u R k hu
          (fun q => commonHighPrimitiveEnergy H a M N q/(q.totient:ℝ))
          (fun q => div_nonneg (commonHighPrimitiveEnergy_nonneg H a M N q)
            (Nat.cast_nonneg _))
      _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          (1/(q.totient:ℝ))*commonPrimitiveEnergy a M N q := by
        apply sum_le_sum
        intro q hq
        unfold commonHighPrimitiveEnergy
        split_ifs
        · exact le_of_eq (by ring)
        · simp only [zero_div]
          exact mul_nonneg (by positivity) (commonPrimitiveEnergy_nonneg a M N q)
      _ ≤ (N:ℝ)^2/((u:ℝ)*V) + 4*(N:ℝ)*(V:ℝ)*commonLogCost u V := by
        simpa only [commonPrimitiveEnergy,commonLogCost] using
          common_primitive_dyadic_unit_bound hu hV a M N ha
      _ ≤ _ := by
        unfold commonHighCost
        exact add_le_add hfirst hsecond
  · have hzero : (∑ v ∈ commonDyadicCell R k,
        commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) = 0 := by
      apply sum_eq_zero
      intro v hv
      have hn : ¬ H < ((u*v:ℕ):ℝ) := fun h => hhas ⟨v,hv,h⟩
      simp only [commonHighPrimitiveEnergy,if_neg hn,zero_div]
    rw [hzero]
    exact commonHighCost_nonneg hu hR hH

/-- Full high-conductor sum. The logarithmic dyadic count is explicit. -/
theorem common_primitive_high_conductor_bound {u R : ℕ}
    (hu : 0 < u) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ Icc 1 R,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      ((Nat.log2 R+1:ℕ):ℝ)*commonHighCost u R N H := by
  rw [← common_dyadic_sum_eq R
    (fun v => commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ))]
  calc
    _ ≤ ∑ k ∈ range (Nat.log2 R+1), commonHighCost u R N H :=
      sum_le_sum (fun k hk => common_high_dyadic_cell hu hR H hH a M N k ha)
    _ = _ := by simp

theorem common_primitive_high_conductor_uniform {u S R : ℕ}
    (hu : 0 < u) (huS : u ≤ S) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ v ∈ Icc 1 R,
      commonHighPrimitiveEnergy H a M N (u*v)/((u*v).totient:ℝ)) ≤
      ((Nat.log2 R+1:ℕ):ℝ)*commonHighCost S R N H :=
  (common_primitive_high_conductor_bound hu hR H hH a M N ha).trans
    (mul_le_mul_of_nonneg_left (commonHighCost_mono_u H hu hR huS) (by positivity))

/-- All common-q high primitive conductors, including the outer gcd factor h.
This is an unconditional finite estimate with arbitrary unit-bounded coefficients. -/
theorem common_high_primitive_outer (S R : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (H : ℝ) (hH : 0 < H) (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (ha : ∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) :
    (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
      ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
        ∑ d ∈ (h*q).divisors, commonHighPrimitiveEnergy H a M N d) ≤
      (1+Real.log R)^2 *
        (((Nat.log2 R+1:ℕ):ℝ)*commonHighCost S R N H) *
          (1+Real.log S)^4 := by
  apply common_conductor_outer_budget S R hS hR
    (commonHighPrimitiveEnergy H a M N)
    (commonHighPrimitiveEnergy_nonneg H a M N)
  · exact mul_nonneg (Nat.cast_nonneg _) (commonHighCost_nonneg hS hR hH)
  · intro h hh u hu
    have hu0 : 0 < u := Nat.pos_of_mem_divisors hu
    have huS : u ≤ S := (Nat.le_of_dvd (mem_Icc.mp hh).1
      (Nat.dvd_of_mem_divisors hu)).trans (mem_Icc.mp hh).2
    exact common_primitive_high_conductor_uniform hu0 huS hR H hH a M N ha

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_primitive_high_conductor_bound
#print axioms TwinH2.CommonModulusLS.common_high_primitive_outer
