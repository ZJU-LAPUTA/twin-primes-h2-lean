import H2BFISection8Definitions
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge

/-! Rearrangement of the true five-dimensional carrier and uniform divisor
bounds at its denominator scale. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.BFISection8

theorem carrier_sum_fibers (K H J : ℕ) (f : Index → ℝ) :
    (∑ i ∈ carrier K H J, f i) =
      ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, ∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        f (k,(h,j),(l,b)) := by
  simp only [carrier,Finset.sum_product]
  simp_rw [sum_comm (s:=Icc 1 H) (t:=Icc 1 J)]
  simp_rw [sum_comm (s:=Icc 1 K) (t:=Icc 1 J)]

theorem denominator_divisor_envelope {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 0 < J → ∃ T : ℝ, 1 ≤ T ∧
      (∀ n : ℕ, 0 < n → n ≤ J^2 → (n.divisors.card : ℝ) ≤ T) ∧
      1+log J ≤ T ∧ T^5 = C^5*(J : ℝ)^ε := by
  obtain ⟨C,hC,hcompletion⟩ := divisors_completion_loss (ε:=ε/10) (by linarith)
  refine ⟨C,hC,?_⟩
  intro J hJ
  let T := C*(J : ℝ)^(ε/5)
  have hJ' : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  have hbase {n : ℕ} (hn : 0 < n) (hnJ : n ≤ J^2) :
      (n.divisors.card : ℝ)*(3+2*log n) ≤ T := by
    refine (hcompletion n hn).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    calc
      (n : ℝ)^(ε/10) ≤ ((J : ℝ)^2)^(ε/10) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnJ) (by linarith)
      _ = (J : ℝ)^(ε/5) := by
        rw [← Real.rpow_natCast_mul hJ₀]
        congr 1
        push_cast
        ring
  have ht (n : ℕ) (hn : 0 < n) (hnJ : n ≤ J^2) : (n.divisors.card : ℝ) ≤ T := by
    have hnlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*log n)).trans
      (hbase hn hnJ)
  have hcard : (1 : ℝ) ≤ J.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd J,hJ.ne'⟩⟩
  have hlog : 1+log J ≤ T := by
    have hl := log_nonneg hJ'
    apply le_trans _ (hbase hJ hJs)
    exact (show 1+log J ≤ 3+2*log J by linarith).trans
      (le_mul_of_one_le_left (by linarith) hcard)
  have hT : 1 ≤ T := hcard.trans (ht _ hJ hJs)
  have hTK : T^5 = C^5*(J : ℝ)^ε := by
    dsimp only [T]
    rw [mul_pow,← Real.rpow_mul_natCast hJ₀]
    congr 2
    push_cast
    ring
  exact ⟨T,hT,ht,hlog,hTK⟩

#print axioms carrier_sum_fibers
#print axioms denominator_divisor_envelope

end TwinH2.BFISection8
