import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-! The dimension-one upper sieve, its Euler factor, the signed row estimate,
and the square-root cutoff for prime shifts in ordered dyadic boxes. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1

/-- A bounded family of well-factorable upper weights for the sifted boxes at F(2). -/
def H1 : Prop :=
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
    (if d ∣ P (sqrt Q) then (u d).re else 0) *
    ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
  ∀ τ : ℝ, 0<τ → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Y : ℝ in atTop,
    let Q := Y^(541/1000:ℝ)
    ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
      (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ a b c : ℝ,
        (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ) ≤
          ((B Y a b c).card:ℝ)*V (sqrt Q)*(exp eulerMascheroniConstant+τ)+
            ∑ i ∈ s, row Y a b c Q (w i)

/-- The odd-prime Euler product at the square-root cutoff has explicit leading coefficient. -/
def H2 : Prop :=
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
  ∃ τ : ℝ, 0<τ ∧ ∀ᶠ Y : ℝ in atTop,
    V (sqrt (Y^(541/1000:ℝ)))*(exp eulerMascheroniConstant+τ) ≤
      (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y

/-- Signed distribution controls the full-mass remainder of each masked sieve row. -/
def H3 : Prop :=
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
    (if d ∣ P (sqrt Q) then (u d).re else 0) *
    ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
  let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
  let e (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((B Y a b c).filter (fun t => f t%d=2%d)).card:ℂ) -
    (((B Y a b c).filter (fun t => (f t).Coprime d)).card:ℂ)/(d.totient:ℂ)
  ∀ C : ℝ, 0≤C → ∃ A : ℝ, 0≤A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    let Q := Y^(541/1000:ℝ)
    (∀ v : ArithmeticFunction ℂ, wf Q v → ‖∑ d ∈ mods Q, v d*e Y a b c d‖ ≤ C*Y/(log Y)^30) →
    ∀ v : ArithmeticFunction ℂ, wf Q v → row Y a b c Q v ≤ A*Y/(log Y)^6

/-- A prime shift in a large box survives removal of all odd primes below the square-root cutoff. -/
def H4 : Prop :=
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, a+b+c=1 →
    let Q := Y^(541/1000:ℝ)
    (((B Y a b c).filter (fun t => (f t-2).Prime)).card:ℝ) ≤ (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro family density rows passes distribution
  obtain ⟨C,hC,hd⟩ := distribution
  obtain ⟨τ,hτ,he⟩ := density
  obtain ⟨L,hL,hf⟩ := family τ hτ
  obtain ⟨A,hA,hr⟩ := rows C hC
  refine ⟨L*A,mul_nonneg hL hA,?_⟩
  filter_upwards [hd,he,hf,hr,passes,eventually_ge_atTop (1:ℝ)] with Y hdY heY hfY hrY hpY hY
  intro a b c h
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
  let P (z : ℝ) := ∏ p ∈ ps z, p
  let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let row (Y a b c Q : ℝ) (u : ArithmeticFunction ℂ) := ∑ d ∈ mods Q,
    (if d ∣ P (sqrt Q) then (u d).re else 0) *
    ((((B Y a b c).filter (fun t => f t%d=2%d)).card:ℝ) - ((B Y a b c).card:ℝ)/d.totient)
  let Q := Y^(541/1000:ℝ)
  let M : ℝ := (B Y a b c).card
  have hM : 0≤M := Nat.cast_nonneg _
  let k : ℝ := (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y
  change V (sqrt Q)*(exp eulerMascheroniConstant+τ) ≤ k at heY
  obtain ⟨s,w,hs,hw,hcover⟩ := hfY
  have hprime := hpY a b c h.2.2.2.2
  have hcover' := hcover a b c
  have hsum : (∑ i ∈ s, row Y a b c Q (w i)) ≤ (s.card:ℝ)*(A*Y/(log Y)^6) := by
    calc
      _ ≤ ∑ _i ∈ s, (A*Y/(log Y)^6) := sum_le_sum (fun i hi => hrY a b c h (hdY a b c h) (w i) (hw i hi))
      _ = _ := by simp [nsmul_eq_mul]
  have hy : 0≤Y := (by norm_num : (0:ℝ)≤1).trans hY
  have hn : 0≤A*Y/(log Y)^6 := div_nonneg (mul_nonneg hA hy) (by positivity)
  have herr : (∑ i ∈ s, row Y a b c Q (w i)) ≤ (L*A)*Y/(log Y)^6 := by
    calc
      _ ≤ (s.card:ℝ)*(A*Y/(log Y)^6) := hsum
      _ ≤ L*(A*Y/(log Y)^6) := mul_le_mul_of_nonneg_right hs hn
      _ = _ := by ring
  have hmain : M*V (sqrt Q)*(exp eulerMascheroniConstant+τ) ≤ M*k := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left heY hM
  exact (hprime.trans hcover').trans (add_le_add hmain herr)

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1
