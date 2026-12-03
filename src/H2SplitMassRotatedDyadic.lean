import H2SplitMassRotatedZero
import H2SplitFouvryGruppSum

/-! Cauchy on the small modulus axis before expanding the positive square.
The common-axis partition is an equality. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

def dyadicInnerWeight (j : ℕ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if Nat.log2 n=j then g n else 0

def dyadicPositiveEnergy (P D U : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  ∑ q ∈ U, (q : ℝ)*∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*
      ‖blockKernel P D (S : ℝ) g q m‖^2

theorem blockKernel_dyadic_sum (P D : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (q m : ℕ) :
    blockKernel P D (S : ℝ) g q m =
      ∑ j ∈ range (Nat.log2 S+1), blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m := by
  unfold blockKernel
  simp only [factorRange,Nat.floor_natCast]
  rw [sum_comm (s:=range (Nat.log2 S+1)) (t:=P)]
  apply sum_congr rfl
  intro n hn
  rw [fg_dyadic_sum S]
  apply sum_congr rfl
  intro j hj
  rw [commonDyadicCell,sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases h : Nat.log2 t=j <;> by_cases hd : q*t ∈ D <;>
    simp only [dyadicInnerWeight,h,hd,if_true,if_false,zero_mul]

theorem blockKernel_dyadic_cauchy (P D : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (q m : ℕ) :
    ‖blockKernel P D (S : ℝ) g q m‖^2 ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ j ∈ range (Nat.log2 S+1), ‖blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m‖^2 := by
  rw [blockKernel_dyadic_sum P D S g q m]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq (range (Nat.log2 S+1)) (fun _ => (1 : ℝ))
    (fun j => ‖blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m‖)

private theorem positive_on_cauchy (P D U : Finset ℕ) (S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    dyadicPositiveEnergy P D U S g M ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ j ∈ range (Nat.log2 S+1), dyadicPositiveEnergy P D U S (dyadicInnerWeight j g) M := by
  let b : ℝ := (Nat.log2 S+1 : ℕ)
  let V := range (Nat.log2 S+1)
  let W := dyadicCutoffNatSupport M
  let F (j q m : ℕ) := ‖blockKernel P D (S : ℝ) (dyadicInnerWeight j g) q m‖^2
  have hrow (q : ℕ) : (∑ m ∈ W, scaledDyadicCutoff M m*‖blockKernel P D (S : ℝ) g q m‖^2) ≤
      b*(∑ j ∈ V, ∑ m ∈ W, scaledDyadicCutoff M m*F j q m) := by
    calc
      _ ≤ ∑ m ∈ W, scaledDyadicCutoff M m*(b*∑ j ∈ V, F j q m) := by
        exact sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
          (blockKernel_dyadic_cauchy P D S g q m) (scaledDyadicCutoff_nonneg _ _))
      _ = b*(∑ m ∈ W, ∑ j ∈ V, scaledDyadicCutoff M m*F j q m) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro m hm
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [sum_comm (s:=W) (t:=V)]
  calc
    _ ≤ ∑ q ∈ U, (q : ℝ)*(b*(∑ j ∈ V, ∑ m ∈ W, scaledDyadicCutoff M m*F j q m)) :=
      sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (hrow q) (Nat.cast_nonneg _))
    _ = b*(∑ q ∈ U, ∑ j ∈ V, (q : ℝ)*∑ m ∈ W, scaledDyadicCutoff M m*F j q m) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro q hq
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro m hm
      ring
    _ = _ := by rw [sum_comm (s:=U) (t:=V)]; rfl

/-- The two small denominators in each squared block carry the same dyadic
index. No signed off-diagonal square terms have been discarded. -/
theorem smooth_energy_le_dyadic_positive (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ) (M : ℝ) :
    smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g M ≤ ((Nat.log2 S+1 : ℕ) : ℝ)*
      ∑ i ∈ range (Nat.log2 R+1), ∑ j ∈ range (Nat.log2 S+1),
        dyadicPositiveEnergy P D (commonDyadicCell R i) S (dyadicInnerWeight j g) M := by
  have h : smoothWeightedBlockEnergy P D (R : ℝ) (S : ℝ) g M =
      ∑ i ∈ range (Nat.log2 R+1), dyadicPositiveEnergy P D (commonDyadicCell R i) S g M := by
    unfold smoothWeightedBlockEnergy dyadicPositiveEnergy
    simp only [factorRange,Nat.floor_natCast]
    apply fg_dyadic_sum
  rw [h,mul_sum]
  exact sum_le_sum (fun i _ => positive_on_cauchy P D (commonDyadicCell R i) S g M)

#print axioms blockKernel_dyadic_cauchy
#print axioms smooth_energy_le_dyadic_positive
end TwinH2.Linnik
