import H2SplitReciprocalMean

/-! Arbitrary-length incomplete rows for Maynard II §8, with the complete
modulus periods retained in the factor 1 + length/c. -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil

namespace TwinH2.MaynardW4

def phase (c z : ℕ) (y b : ℤ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalPhase c (y*c.gcdB z) (b : ZMod c) else 0

theorem row_eq_sum (c z : ℕ) (y : ℤ) (l u : ℝ) :
    shiftedReciprocalRow c z y l u = ∑ b ∈ Ioc ⌊l⌋ ⌊u⌋, phase c z y b := by
  by_cases hc : c=0
  · simp [shiftedReciprocalRow,phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z <;>
    simp [shiftedReciprocalRow,phase,reciprocalInterval,hc,hz]

theorem row_add (c z : ℕ) (y : ℤ) {l m u : ℝ} (hl : l ≤ m) (hu : m ≤ u) :
    shiftedReciprocalRow c z y l u =
      shiftedReciprocalRow c z y l m + shiftedReciprocalRow c z y m u := by
  simp only [row_eq_sum]
  have hl' := Int.floor_mono hl
  have hu' := Int.floor_mono hu
  have he : Ioc ⌊l⌋ ⌊u⌋ = Ioc ⌊l⌋ ⌊m⌋ ∪ Ioc ⌊m⌋ ⌊u⌋ := by
    ext i
    simp only [mem_Ioc,mem_union]
    omega
  rw [he,sum_union]
  exact disjoint_left.mpr (fun i hi hi' => (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1)

theorem long_row_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c z : ℕ) (y : ℤ) (l u : ℝ), 0 < c → l ≤ u →
      ‖shiftedReciprocalRow c z y l u‖ ≤
        (1+(u-l)/(c : ℝ))*(K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ)) := by
  obtain ⟨K,hK,hr⟩ := shiftedReciprocalRow_norm hε
  refine ⟨K,hK,fun c z y l u hc hlu => ?_⟩
  let W := K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ)
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have blocks (k : ℕ) (l u : ℝ) (hu : l ≤ u) (hlen : u-l ≤ (k : ℝ)*c) :
      ‖shiftedReciprocalRow c z y l u‖ ≤ (k : ℝ)*W := by
    induction k generalizing l with
    | zero =>
      have he : l = u := by push_cast at hlen; linarith
      simp [he,row_eq_sum]
    | succ k ih =>
      let m := min u (l+(c : ℝ))
      have hm : l ≤ m := le_min hu (by linarith)
      have hmu : m ≤ u := min_le_left _ _
      have hml : m ≤ l+(c : ℝ) := min_le_right _ _
      have hrest : u-m ≤ (k : ℝ)*c := by
        dsimp [m]
        rcases le_total u (l+(c : ℝ)) with H | H
        · rw [min_eq_left H,sub_self]
          positivity
        · rw [min_eq_right H]
          push_cast at hlen
          linarith
      rw [row_add c z y hm hmu]
      calc
        _ ≤ ‖shiftedReciprocalRow c z y l m‖ + ‖shiftedReciprocalRow c z y m u‖ :=
          norm_add_le _ _
        _ ≤ W+(k : ℝ)*W := add_le_add (hr c z y l m hc hm (by linarith)) (ih m hmu hrest)
        _ = _ := by push_cast; ring
  let k := ⌈(u-l)/(c : ℝ)⌉₊
  have hlen : u-l ≤ (k : ℝ)*c := (div_le_iff₀ hc').mp (Nat.le_ceil _)
  apply (blocks k l u hlu hlen).trans
  apply mul_le_mul_of_nonneg_right _ hW
  have hk := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlu) hc'.le)
  dsimp [k]
  linarith

theorem row_eq_nat_prefix (c z : ℕ) (y : ℤ) (J : ℕ) :
    shiftedReciprocalRow c z y 0 (J : ℝ) =
      ∑ i ∈ range J, phase c z y ((i : ℤ)+1) := by
  rw [row_eq_sum,Int.floor_zero,Int.floor_natCast]
  symm
  refine sum_bij (fun i _ => (i : ℤ)+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Ioc]
    omega
  · intro i hi j hj h
    omega
  · intro v hv
    simp only [mem_Ioc] at hv
    refine ⟨(v-1).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl

#print axioms row_eq_sum
#print axioms long_row_norm
#print axioms row_eq_nat_prefix
end TwinH2.MaynardW4
