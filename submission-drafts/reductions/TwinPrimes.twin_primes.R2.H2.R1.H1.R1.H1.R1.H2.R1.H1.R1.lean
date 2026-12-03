import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Separate the uniform linear sieve, the progression density bound, and the exact divisor remainder. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-- A uniform dimension-one bound for intervals of odd primes. -/
def H1 : Prop :=
  let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
    (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
      log z/log x*(1+K/log x)
  ∃ K : ℝ, 0≤K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p) → interval S K

/-- An upper linear sieve for arbitrary finite sequences at the square-root cutoff. -/
def H2 : Prop :=
  let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
    (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
      log z/log x*(1+K/log x)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  ∀ K : ℝ, 0≤K → ∀ τ : ℝ, 0<τ → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → interval S K →
    ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
      (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ (I : Finset (ℕ × ℕ × ℕ)) (A : (ℕ × ℕ × ℕ) → ℕ),
        (((I.filter (fun t => (A t).Coprime (S.prod id))).card):ℝ) ≤
          (I.card:ℝ)*(∏ p ∈ S, (1-1/((p:ℝ)-1)))*(exp eulerMascheroniConstant+τ)+
            ∑ i ∈ s, ∑ d ∈ (S.prod id).divisors, ((w i) d).re*
              ((((I.filter (fun t => d ∣ A t)).card):ℝ)-(I.card:ℝ)/d.totient)

/-- A supported divisor remainder agrees with the signed sum over odd residue moduli. -/
def H3 : Prop :=
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  ∀ (I : Finset (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → ℕ), (∀ t ∈ I, 2≤f t) →
    ∀ (P : ℕ) (Q : ℝ), 0<P → P.Coprime 2 → ∀ w : ArithmeticFunction ℂ, (∀ d : ℕ, Q<d → w d=0) →
      (∑ d ∈ P.divisors, (w d).re*((((I.filter (fun t => d ∣ f t-2)).card):ℝ)-(I.card:ℝ)/d.totient)) =
        ∑ d ∈ mods Q, (if d ∣ P then (w d).re else 0)*
          ((((I.filter (fun t => f t%d=2%d)).card):ℝ)-(I.card:ℝ)/d.totient)

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro dimension sieve divisorRows τ hτ
  obtain ⟨K,hK,hinterval⟩ := dimension
  obtain ⟨L,hL,hfamily⟩ := sieve K hK τ hτ
  refine ⟨L,hL,?_⟩
  filter_upwards [(tendsto_rpow_atTop (show (0:ℝ)<541/1000 by norm_num)).eventually hfamily] with Y hY
  let Q := Y^(541/1000:ℝ)
  let S := (range (⌊sqrt Q⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q)
  let P := S.prod id
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q := (mem_filter.mp hp).2
  have hP : 0<P := prod_pos (fun p hp => (hS p hp).1.pos)
  have hodd : P.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact (Nat.coprime_primes (hS p hp).1 Nat.prime_two).mpr (ne_of_gt (hS p hp).2.1)
  obtain ⟨s,w,hs,hw,hcover⟩ := hY S hS (hinterval S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩))
  refine ⟨s,w,hs,hw,?_⟩
  intro a b c
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let I := B Y a b c
  have hmin (t : ℕ × ℕ × ℕ) (ht : t∈I) : 2≤f t := by
    obtain ⟨h1,h23⟩ := mem_product.mp ht
    obtain ⟨h2,h3⟩ := mem_product.mp h23
    have k1 := (mem_filter.mp h1).2.2.two_le
    have k2 := (mem_filter.mp h2).2.2.two_le
    have k3 := (mem_filter.mp h3).2.2.two_le
    exact (by decide : 2 ≤ 2*2*2).trans (Nat.mul_le_mul (Nat.mul_le_mul k1 k2) k3)
  have hc := hcover I (fun t => f t-2)
  refine hc.trans_eq (congrArg (fun v : ℝ =>
    (I.card:ℝ)*(∏ p ∈ S, (1-1/((p:ℝ)-1)))*(exp eulerMascheroniConstant+τ)+v) ?_)
  exact sum_congr rfl (fun i hi => divisorRows I f hmin P Q hP hodd (w i) (hw i hi).1.1)

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
