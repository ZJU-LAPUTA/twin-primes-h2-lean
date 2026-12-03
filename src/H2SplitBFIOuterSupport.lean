import H2SplitBFIOuter
import H2QErrorBudget

/-! Physical carrier and multiplicity estimates for the Cauchy bound
on one sign and fixed common divisor of the small factors. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions
namespace TwinH2.BFISection8

private theorem positive_card_le {U : Finset ℕ} {B : ℝ} (hB : 0≤B)
    (hU : ∀ j ∈ U, 0<j ∧ (j:ℝ)≤B) : (U.card:ℝ)≤B := by
  have hsub : U ⊆ Icc 1 ⌊B⌋₊ := fun j hj => mem_Icc.mpr
    ⟨(hU _ hj).1,Nat.le_floor (hU _ hj).2⟩
  have hcard : U.card ≤ ⌊B⌋₊ := by simpa using card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hB)

/-- The short-prime interval has width N. Thus each nonzero signed shift
is at most N/(Rt); a positive gcd indexes one family of actual BFI rows. -/
theorem shift_support (N Q R : ℝ) (hN : 0<N) (hQ : 0<Q) (hR : 0<R)
    (t : ℕ) (ht : 0<t) (U V : Finset ℕ)
    (hU : ∀ j ∈ U, 0<j ∧ (j:ℝ)≤Q/t)
    (hV : ∀ r ∈ V, R≤(r:ℝ) ∧ (r:ℝ)≤2*R)
    (O : Finset ShiftRow) (forward : Bool)
    (hO : ∀ x ∈ O, x.p ∈ boxPrimes N ∧ x.d ∈ boxPrimes N ∧ x.s ∈ U ∧ x.r ∈ V ∧
      0<x.k ∧ shiftAt forward t x) :
    (∀ x ∈ O, x.p*x.s ∈ Icc 1 ⌊4*N*(Q/t)⌋₊ ∧ x.d ∈ Icc 1 ⌊2*N⌋₊ ∧
      x.k ∈ Icc 1 ⌊N/(R*t)⌋₊) ∧ (O.card:ℝ) ≤ 4*N^2*Q/(t:ℝ)^2 := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hQt := div_pos hQ ht'
  have hRt := mul_pos hR ht'
  have bounds (x : ShiftRow) (hx : x ∈ O) :
      x.p*x.s ∈ Icc 1 ⌊4*N*(Q/t)⌋₊ ∧ x.d ∈ Icc 1 ⌊2*N⌋₊ ∧ x.k ∈ Icc 1 ⌊N/(R*t)⌋₊ := by
    obtain ⟨hp,hd,hs,hr,hk,hshift⟩ := hO x hx
    obtain ⟨hpp,hpL,hpU⟩ := mem_boxPrimes_data hN.le hp
    obtain ⟨hdp,hdL,hdU⟩ := mem_boxPrimes_data hN.le hd
    obtain ⟨hs0,hsU⟩ := hU x.s hs
    have hstep : (x.r:ℝ)*(t*x.k) ≤ N := by
      cases forward
      · simp only [shiftAt,Bool.false_eq_true,if_false] at hshift
        have hz := congrArg (fun n : ℕ => (n:ℝ)) hshift
        push_cast at hz
        linarith only [hz,hdL,hpU]
      · simp only [shiftAt,if_true] at hshift
        have hz := congrArg (fun n : ℕ => (n:ℝ)) hshift
        push_cast at hz
        linarith only [hz,hpL,hdU]
    have hkU : (x.k:ℝ) ≤ N/(R*t) := by
      apply (le_div_iff₀ hRt).mpr
      calc
        _ = R*(t*x.k) := by ring
        _ ≤ (x.r:ℝ)*(t*x.k) :=
          mul_le_mul_of_nonneg_right (hV _ hr).1 (by positivity)
        _ ≤ N := hstep
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hpp.pos hs0,Nat.le_floor ?_⟩,
      mem_Icc.mpr ⟨hdp.pos,Nat.le_floor hdU⟩,mem_Icc.mpr ⟨hk,Nat.le_floor hkU⟩⟩
    rw [Nat.cast_mul]
    exact mul_le_mul (hpU.trans (by linarith)) hsU (Nat.cast_nonneg _) (by positivity)
  refine ⟨bounds,?_⟩
  let B := Icc 1 ⌊N/(R*t)⌋₊
  have hcard := shift_rows_card O t forward (boxPrimes N) U V B (fun x hx => by
    obtain ⟨hp,_,hs,hr,_,hf⟩ := hO x hx
    exact ⟨hp,hs,hr,(bounds x hx).2.2,hf⟩)
  have hP := TwinH2.boxPrimes_card_le_twice hN.le
  have hS := positive_card_le hQt.le hU
  have hV' : (V.card:ℝ)≤2*R := positive_card_le (by positivity) (fun r hr =>
    ⟨Nat.cast_pos.mp (hR.trans_le (hV _ hr).1),(hV _ hr).2⟩)
  have hB : (B.card:ℝ) ≤ N/(R*t) := by
    simpa [B] using Nat.floor_le (div_nonneg hN.le hRt.le)
  have hc := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hc
  apply hc.trans
  calc
    _ ≤ (2*N)*(Q/t)*((2*R)*(N/(R*t))) := by gcongr
    _ = _ := by field_simp; ring

end TwinH2.BFISection8

#print axioms TwinH2.BFISection8.shift_support
