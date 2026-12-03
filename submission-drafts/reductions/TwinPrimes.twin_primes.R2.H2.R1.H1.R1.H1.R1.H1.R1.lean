import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Rotate the two longer prime intervals and use the factorization at the prescribed level. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1

/-- A bilinear discrepancy estimate with the smaller long prime in the first coordinate. -/
def H1 : Prop :=
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
    9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
    ∀ f g : ArithmeticFunction ℂ, one (Y^(u-1/1000)) f → one (Y^(542/1000-u)) g →
      ‖∑ d ∈ mods (Y^(541/1000:ℝ)), (f*g) d * err Y u a v d‖ ≤ C*Y/(log Y)^30

/-- Permuting the prime intervals preserves both counts in the discrepancy for each modulus. -/
def H2 : Prop :=
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  ∀ Y a b c : ℝ, ∀ d : ℕ, err Y a b c d = err Y (min b c) a (max b c) d

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro bound permute
  obtain ⟨C,hC,hbound⟩ := bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with Y hb hY
  intro a b c hang
  dsimp only
  intro w hw
  obtain ⟨ha,hA,hb₀,hc₀,hsum⟩ := hang
  let u := min b c
  let v := max b c
  have hu : 39/100≤u := le_min hb₀ hc₀
  have huv : u≤v := (min_le_left b c).trans (le_max_left b c)
  have hsum' : u+a+v=1 := by
    change min b c+a+max b c=1
    linarith only [min_add_max b c,hsum]
  have hu' : u≤455/1000 := by linarith
  have hpos : 0<Y := by linarith
  have hR : 1≤Y^(u-1/1000) := one_le_rpow hY (by linarith)
  have hS : 1≤Y^(542/1000-u) := one_le_rpow hY (by linarith)
  have hprod : Y^(541/1000:ℝ)=Y^(u-1/1000)*Y^(542/1000-u) := by
    rw [← rpow_add hpos]
    congr 1
    ring
  obtain ⟨f,g,hf,hg,hwfg⟩ := hw.2 _ _ hR hS hprod
  have bound' := hb a u v ha hA hu huv hsum' f g hf hg
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  change ‖∑ d ∈ mods (Y^(541/1000:ℝ)), w d * err Y a b c d‖ ≤ _
  rw [hwfg]
  calc
    _ = ‖∑ d ∈ mods (Y^(541/1000:ℝ)), (f*g) d * err Y u a v d‖ := by
      congr 1
      exact sum_congr rfl fun d _ => congrArg (fun x : ℂ => (f*g) d * x) (permute Y a b c d)
    _ ≤ _ := bound'

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1
