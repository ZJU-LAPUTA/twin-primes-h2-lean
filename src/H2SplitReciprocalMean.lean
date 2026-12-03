import H2WeilBridge
import H2QGcdMean

/-! The nonzero-numerator reciprocal rectangle after completion in the
three-factor approach. The numerator may contain the full shift and frequency
product. A modular inverse of z depends on c and preserves the gcd loss. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.ReciprocalWeil

theorem bezout_residue_inverse (c z : ℕ) (h : c.Coprime z) :
    (z : ZMod c)*(c.gcdB z : ZMod c) = 1 := by
  have he : (c : ℤ)*c.gcdA z + (z : ℤ)*c.gcdB z = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab c z).symm
  have hm := congrArg (fun n : ℤ => (n : ZMod c)) he
  simpa using hm

def shiftedReciprocalRow (c z : ℕ) (y : ℤ) (l u : ℝ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalInterval c (y*c.gcdB z) l u else 0

private theorem shiftedReciprocalRow_norm_short {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c z : ℕ) (y : ℤ) (l u : ℝ), 0 < c → l ≤ u → u-l ≤ c →
      ‖shiftedReciprocalRow c z y l u‖ ≤ K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ) := by
  obtain ⟨K,hK,hb⟩ := reciprocalInterval_fouvry hε
  refine ⟨K,hK,?_⟩
  intro c z y l u hc hlu hlen
  have : NeZero c := ⟨hc.ne'⟩
  by_cases hz : c.Coprime z
  · have hcop := (localGlobal_bezout_coprime c z hz).1
    have hg : c.gcd (y*c.gcdB z).natAbs = c.gcd y.natAbs := by
      rw [Int.natAbs_mul]
      exact hcop.symm.gcd_mul_right_cancel_right _
    simpa only [shiftedReciprocalRow, dif_neg hc.ne', if_pos hz, hg] using
      hb c inferInstance (y*c.gcdB z) l u hlu hlen
  · simp only [shiftedReciprocalRow,dif_neg hc.ne',if_neg hz,norm_zero]
    positivity

private theorem shiftedReciprocalRow_split (c z : ℕ) (y : ℤ) {l m u : ℝ}
    (hm : l ≤ m) (hu : m ≤ u) :
    shiftedReciprocalRow c z y l u = shiftedReciprocalRow c z y l m + shiftedReciprocalRow c z y m u := by
  by_cases hc : c=0
  · simp [shiftedReciprocalRow,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z
  · simp only [shiftedReciprocalRow, dif_neg hc, if_pos hz, reciprocalInterval]
    have hm' := Int.floor_mono hm
    have hu' := Int.floor_mono hu
    have he : Ioc ⌊l⌋ ⌊u⌋ = Ioc ⌊l⌋ ⌊m⌋ ∪ Ioc ⌊m⌋ ⌊u⌋ := by
      ext i
      simp only [mem_Ioc,mem_union]
      omega
    have hd : Disjoint (Ioc ⌊l⌋ ⌊m⌋) (Ioc ⌊m⌋ ⌊u⌋) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1
    rw [he,sum_union hd]
  · simp [shiftedReciprocalRow,hc,hz]

/-- Up to four modulus lengths with arbitrary real interval endpoints. -/
theorem shiftedReciprocalRow_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c z : ℕ) (y : ℤ) (l u : ℝ), 0 < c → l ≤ u → u-l ≤ 4*c →
      ‖shiftedReciprocalRow c z y l u‖ ≤ K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ) := by
  obtain ⟨K,hK,hb⟩ := shiftedReciprocalRow_norm_short hε
  refine ⟨4*K,by positivity,?_⟩
  intro c z y l u hc hlu hlen
  let B := K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ)
  have two (i j : ℝ) (hij : i ≤ j) (hj : j-i ≤ 2*c) : ‖shiftedReciprocalRow c z y i j‖ ≤ 2*B := by
    rw [shiftedReciprocalRow_split c z y (m := (i+j)/2) (by linarith) (by linarith)]
    exact (norm_add_le _ _).trans ((add_le_add (hb c z y _ _ hc (by linarith) (by linarith))
      (hb c z y _ _ hc (by linarith) (by linarith))).trans_eq (by dsimp [B]; ring))
  rw [shiftedReciprocalRow_split c z y (m := (l+u)/2) (by linarith) (by linarith)]
  exact (norm_add_le _ _).trans ((add_le_add (two _ _ (by linarith) (by linarith))
    (two _ _ (by linarith) (by linarith))).trans_eq (by dsimp [B]; ring))

/-- A complete finite two-variable estimate, uniform in the twist z, all
real row endpoints, bounded complex modulus weights and nonzero integer y. -/
theorem reciprocal_rectangle_mean {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (C : ℝ) (z : ℕ) (y : ℤ), 1 ≤ C → y ≠ 0 →
      ∀ (w : ℕ → ℂ) (l u : ℕ → ℝ), (∀ c ∈ dyadicModuli C, ‖w c‖ ≤ 1) →
      (∀ c ∈ dyadicModuli C, l c ≤ u c ∧ u c-l c ≤ 4*C) →
      ‖∑ c ∈ dyadicModuli C, w c*shiftedReciprocalRow c z y (l c) (u c)‖ ≤
        K*(2*C)^(1/2+ε : ℝ)*(2*C*y.natAbs.divisors.card) := by
  obtain ⟨K,hK,hrow⟩ := shiftedReciprocalRow_norm hε
  refine ⟨K,hK,?_⟩
  intro C z y hC hy w l u hw hu
  have hC0 : 0 ≤ 2*C := by linarith
  have hk := mul_nonneg hK.le (Real.rpow_nonneg hC0 (1/2+ε))
  calc
    _ ≤ ∑ c ∈ dyadicModuli C, ‖w c*shiftedReciprocalRow c z y (l c) (u c)‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ dyadicModuli C, K*(2*C)^(1/2+ε : ℝ)*sqrt (c.gcd y.natAbs : ℝ) := by
      apply sum_le_sum
      intro c hc
      have hbounds := dyadicModuli_bounds hc hC
      have hc' : 0 < (c : ℝ) := by linarith only [hC,hbounds.1]
      rw [norm_mul]
      calc
        _ ≤ 1*‖shiftedReciprocalRow c z y (l c) (u c)‖ := mul_le_mul_of_nonneg_right (hw c hc) (norm_nonneg _)
        _ ≤ K*sqrt (c.gcd y.natAbs : ℝ)*(c:ℝ)^(1/2+ε : ℝ) := by
          rw [one_mul]
          exact hrow c z y _ _ (Nat.cast_pos.mp hc') (hu c hc).1 (by linarith [(hu c hc).2,hbounds.1])
        _ ≤ K*sqrt (c.gcd y.natAbs : ℝ)*(2*C)^(1/2+ε : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc'.le hbounds.2 (by linarith)) (by positivity)
        _ = _ := by ring
    _ = K*(2*C)^(1/2+ε : ℝ)*(∑ c ∈ dyadicModuli C, sqrt (c.gcd y.natAbs : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_sqrt_gcd_int hC y hy) hk

end TwinH2.ReciprocalWeil

#print axioms TwinH2.ReciprocalWeil.bezout_residue_inverse
#print axioms TwinH2.ReciprocalWeil.shiftedReciprocalRow_norm
#print axioms TwinH2.ReciprocalWeil.reciprocal_rectangle_mean
