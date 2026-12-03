import H2MaynardW4Offdiag

/-! All divisor and harmonic losses in the finite BFI bound can be
paid uniformly by any positive power of one common input scale. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8

theorem common_loss (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ E : ℝ, 0 < E ∧ ∀ (U : ℝ), 2 ≤ U →
      ∀ (C D K H J : ℕ), 0 < C → 0 < D → 0 < J →
      (C : ℝ) ≤ U → (D : ℝ) ≤ U → (K : ℝ) ≤ U → (H : ℝ) ≤ U → (J : ℝ) ≤ U →
      ((H : ℝ)*J)^δ ≤ E*U^ε ∧
      ((D : ℝ)*(J : ℝ)^2)^δ*((a.natAbs : ℝ)*K*(2*H*J))^δ*(2+(K : ℝ)*H*J)^δ*
        (1+log D) ≤ E*U^ε ∧
      (1+log C)*(1+log D)*(1+log J) ≤ E*U^ε := by
  let δ := ε/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L,hL,hl⟩ := divisors_completion_loss hδ
  let B := (2*(a.natAbs : ℝ))^δ*(3 : ℝ)^δ*L
  let E := 1+B+L^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨δ,hδ,E,hE,fun U hU C D K H J hC hD hJ cU dU kU hU' jU => ?_⟩
  have u1 : 1 ≤ U := by linarith
  have u0 := zero_le_one.trans u1
  let t := U^δ
  have t1 : 1 ≤ t := Real.one_le_rpow u1 hδ.le
  have t0 := zero_le_one.trans t1
  have tp (p : ℕ) : (U^p)^δ=t^p := by
    dsimp [t]
    rw [← Real.rpow_natCast_mul u0,← Real.rpow_mul_natCast u0]
    congr 1
    ring
  have t10 : t^10 = U^ε := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast u0]
    congr 1
    dsimp [δ]
    ring
  have logBd (n : ℕ) (hn : 0 < n) (hnU : (n : ℝ) ≤ U) : 1+log n ≤ L*t := by
    have hlog := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    have hcard : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
    apply (show 1+log n ≤ 3+2*log n by linarith).trans
    apply (le_mul_of_one_le_left (by linarith) hcard).trans ((hl n hn).trans _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnU hδ.le) hL.le
  have coef1 : ((H : ℝ)*J)^δ ≤ t^2 := by
    rw [← tp,sq]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul hU' jU (Nat.cast_nonneg _) u0) hδ.le
  have coef2 : ((D : ℝ)*(J : ℝ)^2)^δ ≤ t^3 := by
    rw [← tp]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    calc _ ≤ U*U^2 := by gcongr
         _ = _ := by ring
  have coef3 : ((a.natAbs : ℝ)*K*(2*H*J))^δ ≤ (2*(a.natAbs : ℝ))^δ*t^3 := by
    rw [← tp,← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    calc _ ≤ (a.natAbs : ℝ)*U*(2*U*U) := by gcongr
         _ = _ := by ring
  have coef4 : (2+(K : ℝ)*H*J)^δ ≤ (3 : ℝ)^δ*t^3 := by
    rw [← tp,← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    have hp : 1 ≤ U^3 := one_le_pow₀ u1
    calc _ ≤ 2+U*U*U := by gcongr
         _ ≤ _ := by nlinarith
  rw [← t10]
  constructor
  · apply coef1.trans
    apply (pow_le_pow_right₀ t1 (by decide : 2 ≤ 10)).trans
    exact le_mul_of_one_le_left (by positivity) (by dsimp [E]; linarith [pow_nonneg hL.le 3])
  constructor
  · calc
      _ ≤ t^3*((2*(a.natAbs : ℝ))^δ*t^3)*((3 : ℝ)^δ*t^3)*(L*t) := by
        have hlg := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
        gcongr
        exact logBd D hD dU
      _ = B*t^10 := by dsimp [B]; ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp [E]; linarith [pow_nonneg hL.le 3]
  · calc
      _ ≤ (L*t)*(L*t)*(L*t) := by
        have h1 := log_nonneg (show 1 ≤ (C : ℝ) by exact_mod_cast hC)
        have h2 := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
        have h3 := log_nonneg (show 1 ≤ (J : ℝ) by exact_mod_cast hJ)
        gcongr <;> apply logBd <;> assumption
      _ = L^3*t^3 := by ring
      _ ≤ _ := mul_le_mul (by dsimp [E]; linarith) (pow_le_pow_right₀ t1 (by decide : 3 ≤ 10))
        (by positivity) hE.le

#print axioms common_loss
end TwinH2.BFISection8
