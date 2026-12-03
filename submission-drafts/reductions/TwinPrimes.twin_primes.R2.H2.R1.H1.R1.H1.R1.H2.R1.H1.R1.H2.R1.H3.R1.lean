import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Compare the rounded mean to the ordinary Rosser upper density at its internal cutoff, then pay the Euler product ratio. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-- Comparison of the rounded mean with ordinary upper Rosser weights on the large primes. -/
def H1 : Prop :=
  let mean (e Q : ℝ) (S : Finset ℕ) :=
    let D := Q^(1+e+e^9)⁻¹
    let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
    let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
    ∑ d ∈ (S.prod id).divisors, (let v : ℝ :=
        let t := d.primeFactors \ B
        let m := (d.primeFactors ∩ B).prod id
        let g (j : ℕ) := D^(e^2*(1+e^9)^j)
        let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
        let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
          let J := t.filter (p≤·)
          J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
        let large : ℝ := if Even t.card then (if cut b then 1 else 0)
          else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
        let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
          (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
        if d.primeFactors ⊆ A then large *
          (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0
      v/d.totient)
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
    (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
        ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
      then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
    ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
      mean e Q S ≤ V (B e Q S)*R (D e Q) (A e Q S \ B e Q S) + V (A e Q S)*t

/-- The density of the ordinary upper sieve at level two on the large primes. -/
def H2 : Prop :=
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
    (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
        ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
      then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
    ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
      V (B e Q S)*R (D e Q) (A e Q S \ B e Q S) ≤ V (A e Q S)*(exp eulerMascheroniConstant+t)

/-- The loss from truncating the outer primes at the internal square-root scale. -/
def H3 : Prop :=
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
    ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
      V (A e Q S) ≤ V S*(1+t)

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro comparison ordinary truncation K hK τ hτ
  let E := exp eulerMascheroniConstant
  let f (t : ℝ) := (1+t)*(E+2*t)
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have he := hc.eventually (gt_mem_nhds (lt_add_of_pos_right (f 0) hτ))
  obtain ⟨t,ht,_,hsmall⟩ := ((eventually_lt_nhds (by norm_num : (0:ℝ)<1)).and he).exists_gt
  have htprice : (1+t)*(E+2*t) ≤ E+τ := by simpa only [f,mul_zero,add_zero,one_mul] using hsmall.le
  obtain ⟨ηc,hc,hcomp⟩ := comparison K hK t ht
  obtain ⟨ηr,hr,hrough⟩ := ordinary K hK t ht
  obtain ⟨ηv,hv,hedge⟩ := truncation K hK t ht
  let m := min (1/8:ℝ) (min ηc (min ηr ηv))
  have hm : 0 < m := lt_min (by norm_num) (lt_min hc (lt_min hr hv))
  have hmc : m ≤ ηc := (min_le_right _ _).trans (min_le_left _ _)
  have hmr : m ≤ ηr := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmv : m ≤ ηv := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let e := m/2
  have hpos : 0<e := half_pos hm
  have hem : e < m := half_lt_self hm
  have he8 : e<1/8 := hem.trans_le (min_le_left _ _)
  refine ⟨e,hpos,he8,?_⟩
  filter_upwards [hcomp e hpos (hem.trans_le hmc) he8,hrough e hpos (hem.trans_le hmr) he8,
    hedge e hpos (hem.trans_le hmv) he8] with Q h1 h2 h3
  intro S hS hi
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  have hV : 0≤V S := by
    apply prod_nonneg
    intro p hp
    have h2 : (2:ℝ)<p := by exact_mod_cast (hS p hp).2.1
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith))
  have hp : 0≤E+2*t := by dsimp [E]; positivity
  calc
    _ ≤ _ := h1 S hS hi
    _ ≤ V (A e Q S)*(E+t) + V (A e Q S)*t := add_le_add (h2 S hS hi) le_rfl
    _ = V (A e Q S)*(E+2*t) := by ring
    _ ≤ (V S*(1+t))*(E+2*t) := mul_le_mul_of_nonneg_right (h3 S hS hi) hp
    _ = V S*((1+t)*(E+2*t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htprice hV

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
