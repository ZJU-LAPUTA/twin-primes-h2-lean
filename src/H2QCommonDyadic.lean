import H2QCommonConductorSums
import Mathlib.Data.Nat.Log

/-! Exact finite dyadic partition used for the common-u high-conductor bound. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

noncomputable def commonDyadicCell (R k : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun v => Nat.log2 v = k)

theorem common_dyadic_index {R v : ℕ} (hv : v ∈ Icc 1 R) :
    Nat.log2 v < Nat.log2 R+1 := by
  have h := Nat.log_mono_right (b:=2) (mem_Icc.mp hv).2
  simp only [← Nat.log2_eq_log_two] at h
  omega

theorem common_dyadic_bounds {R k v : ℕ} (hv : v ∈ commonDyadicCell R k) :
    2^k ≤ v ∧ v ≤ 2*(2^k) ∧ 2^k ≤ R := by
  obtain ⟨hv,hk⟩ := mem_filter.mp hv
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hlo : 2^k ≤ v := by rw [← hk]; exact Nat.log2_self_le hv0.ne'
  have hhi : v < 2^(k+1) := by rw [← hk]; exact Nat.lt_log2_self
  have he : 2^(k+1) = 2*(2^k) := by ring
  rw [he] at hhi
  exact ⟨hlo,hhi.le,hlo.trans (mem_Icc.mp hv).2⟩

theorem common_dyadic_sum_eq (R : ℕ) (F : ℕ → ℝ) :
    (∑ k ∈ range (Nat.log2 R+1), ∑ v ∈ commonDyadicCell R k, F v) =
      ∑ v ∈ Icc 1 R, F v := by
  simp_rw [commonDyadicCell,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have hidx := common_dyadic_index hv
  simp only [sum_ite_eq,mem_range,if_pos hidx]

theorem common_dyadic_image_subset {u R k : ℕ} (hu : 0 < u) :
    (commonDyadicCell R k).image (fun v => u*v) ⊆
      (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q) := by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  obtain ⟨hlo,hhi,hR⟩ := common_dyadic_bounds hv
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_le_mul_left u hlo,Nat.mul_le_mul_left u hhi⟩,dvd_mul_right u v⟩

/-- Enlarging a dyadic cell to the full common-u conductor block costs no multiplicity. -/
theorem common_dyadic_cell_le (u R k : ℕ) (hu : 0 < u)
    (F : ℕ → ℝ) (hF : ∀ q, 0 ≤ F q) :
    (∑ v ∈ commonDyadicCell R k, F (u*v)) ≤
      ∑ q ∈ (Icc (u*(2^k)) (u*(2*(2^k)))).filter (fun q => u ∣ q), F q := by
  have hi : ∀ v ∈ commonDyadicCell R k, ∀ w ∈ commonDyadicCell R k,
      u*v = u*w → v = w :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hu he
  calc
    _ = ∑ q ∈ (commonDyadicCell R k).image (fun v => u*v), F q :=
      (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (common_dyadic_image_subset hu)
      (fun q _ _ => hF q)

noncomputable def commonLogCost (u R : ℕ) : ℝ :=
  2*(Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2)+14

theorem commonLogCost_nonneg {u R : ℕ} (hu : 0 < u) (hR : 0 < R) :
    0 ≤ commonLogCost u R := by
  have ht : 1 ≤ (u:ℝ)*(2*(R:ℝ))^2 := by
    exact_mod_cast (Nat.mul_pos hu (pow_pos (by omega : 0 < 2*R) 2))
  have hl : 0 ≤ Real.log ((u:ℝ)*(2*(R:ℝ))^2)/Real.log 2 :=
    div_nonneg (Real.log_nonneg ht) (Real.log_pos (by norm_num)).le
  unfold commonLogCost
  positivity

theorem commonLogCost_mono {u U v V : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huU : u ≤ U) (hvV : v ≤ V) :
    commonLogCost u v ≤ commonLogCost U V := by
  have hmul : (u:ℝ)*(2*(v:ℝ))^2 ≤ (U:ℝ)*(2*(V:ℝ))^2 := by
    exact_mod_cast Nat.mul_le_mul huU
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hvV) 2)
  have hl := Real.log_le_log (by positivity : 0 < (u:ℝ)*(2*(v:ℝ))^2) hmul
  have hd := div_le_div_of_nonneg_right hl (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  unfold commonLogCost
  linarith

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_dyadic_sum_eq
#print axioms TwinH2.CommonModulusLS.common_dyadic_cell_le
