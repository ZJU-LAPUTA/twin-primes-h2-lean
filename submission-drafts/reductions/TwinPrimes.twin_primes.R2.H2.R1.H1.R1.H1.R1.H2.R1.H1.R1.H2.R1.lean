import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! The square-root linear sieve via pointwise upper weights, their common factorization and their mean density. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

private theorem apply_majorant {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℕ)
    (P : ℕ) (s : Finset κ) (w : κ → ArithmeticFunction ℂ) (u : ℕ → ℝ) (bound : ℝ)
    (hcoeff : ∀ d ∈ P.divisors, (∑ i ∈ s, ((w i) d).re)=u d)
    (hpoint : ∀ n : ℕ, (if n.Coprime P then 1 else 0 : ℝ) ≤
      ∑ d ∈ P.divisors, if d ∣ n then u d else 0)
    (hmean : (∑ d ∈ P.divisors, u d/d.totient) ≤ bound) :
    (((I.filter (fun t => (a t).Coprime P)).card):ℝ) ≤ (I.card:ℝ)*bound +
      ∑ i ∈ s, ∑ d ∈ P.divisors, ((w i) d).re*
        ((((I.filter (fun t => d ∣ a t)).card):ℝ)-(I.card:ℝ)/d.totient) := by
  classical
  let N (d : ℕ) : ℝ := (I.filter (fun t => d ∣ a t)).card
  let E (d : ℕ) := N d-(I.card:ℝ)/d.totient
  have hsum (d : ℕ) : (∑ t ∈ I, if d ∣ a t then u d else 0)=u d * N d := by
    rw [show N d = ∑ t ∈ I, if d ∣ a t then (1:ℝ) else 0 from (Finset.sum_boole _ _).symm, mul_sum]
    exact sum_congr rfl (fun t _ => by by_cases h : d ∣ a t <;> simp [h])
  have hchange : (∑ d ∈ P.divisors, u d*E d) =
      ∑ i ∈ s, ∑ d ∈ P.divisors, ((w i) d).re*E d := by
    rw [sum_comm (s:=s) (t:=P.divisors)]
    apply sum_congr rfl
    intro d hd
    rw [← sum_mul,hcoeff d hd]
  calc
    _ = ∑ t ∈ I, if (a t).Coprime P then (1:ℝ) else 0 := (Finset.sum_boole _ _).symm
    _ ≤ ∑ t ∈ I, ∑ d ∈ P.divisors, if d ∣ a t then u d else 0 :=
      sum_le_sum (fun t _ => hpoint (a t))
    _ = ∑ d ∈ P.divisors, u d*N d := by rw [sum_comm]; exact sum_congr rfl (fun d _ => hsum d)
    _ = (I.card:ℝ)*(∑ d ∈ P.divisors, u d/d.totient) + ∑ d ∈ P.divisors, u d*E d := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun d _ => by dsimp [E]; ring)
    _ ≤ (I.card:ℝ)*bound+∑ d ∈ P.divisors, u d*E d :=
      add_le_add (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)) le_rfl
    _ = _ := congrArg ((I.card:ℝ)*bound+·) hchange

/-- A common factorization of the rounded Rosser coefficient on divisors of the primorial. -/
def H1 : Prop :=
  let W (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
    let D := Q^(1+e+e^9)⁻¹
    let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
    let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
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
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  ∀ e : ℝ, 0<e → e<1/8 → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) →
    ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
      (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ d ∈ (S.prod id).divisors,
        (∑ i ∈ s, ((w i) d).re) = W e Q S d

/-- The sum of the rounded weights over divisors majorizes the sifted indicator of every integer. -/
def H2 : Prop :=
  let W (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
    let D := Q^(1+e+e^9)⁻¹
    let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
    let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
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
  ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → ∀ n : ℕ,
    (if n.Coprime (S.prod id) then 1 else 0 : ℝ) ≤
      ∑ d ∈ (S.prod id).divisors, if d ∣ n then W e Q S d else 0

/-- The density of the prescribed upper coefficient at the external endpoint. -/
def H3 : Prop :=
  let W (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
    let D := Q^(1+e+e^9)⁻¹
    let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
    let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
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
  let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
    (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
      log z/log x*(1+K/log x)
  ∀ K : ℝ, 0≤K → ∀ τ : ℝ, 0<τ → ∃ e : ℝ, 0<e ∧ e<1/8 ∧ ∀ᶠ Q : ℝ in atTop,
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → interval S K →
      (∑ d ∈ (S.prod id).divisors, W e Q S d/d.totient) ≤
        (∏ p ∈ S, (1-1/((p:ℝ)-1)))*(exp eulerMascheroniConstant+τ)

theorem main : H1 → H2 → H3 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro decomposition majorant mean K hK τ hτ
  obtain ⟨e,he,he8,hd⟩ := mean K hK τ hτ
  obtain ⟨L,hL,hf⟩ := decomposition e he he8
  refine ⟨L,hL,?_⟩
  filter_upwards [hf,majorant e he he8,hd] with Q hf hp hd
  intro S hS hi
  obtain ⟨s,w,hs,hw,hcoeff⟩ := hf S hS
  refine ⟨s,w,hs,hw,?_⟩
  intro I a
  rw [mul_assoc]
  exact apply_majorant I a (S.prod id) s w _ _ hcoeff (hp S hS) (hd S hS hi)

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
