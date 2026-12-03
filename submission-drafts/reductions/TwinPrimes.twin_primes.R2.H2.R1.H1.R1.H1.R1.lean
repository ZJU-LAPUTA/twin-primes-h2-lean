import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1
import Mathlib

/-! Distribution of well-factorable weights, the upper sieve, prime density,
and logarithmic coordinates for short multiplicative boxes. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped BigOperators Classical Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1

/-- Signed discrepancy at level 541/1000 for every well-factorable weight on odd moduli. -/
def H1 : Prop :=
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
  let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
      ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
  ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    let Q := Y^(541/1000:ℝ)
    ∀ w : ArithmeticFunction ℂ, factorable Q w →
      ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30

/-- An upper linear sieve turns level-541/1000 signed distribution into a bound for prime shifts. -/
def H2 : Prop :=
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
  let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
      ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
  let K := 4*(6603/10000:ℝ)/(541/1000)
  (∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    let Q := Y^(541/1000:ℝ)
    ∀ w : ArithmeticFunction ℂ, factorable Q w →
      ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30) →
  ∃ R : ℝ, 0≤R ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
    (((box Y a b c).filter (fun t => (prod t-2).Prime)).card : ℝ) ≤
      ((box Y a b c).card:ℝ)*((K+1/10000)/log Y)+R*Y/(log Y)^6

/-- The ordinary prime number theorem bounds the density of all balanced dyadic prime boxes. -/
def H3 : Prop :=
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  ∀ η ε : ℝ, 0<η → 0<ε → ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
    η≤a → η≤b → η≤c → a+b+c=1 →
    ((box Y a b c).card : ℝ) ≤ (1+ε)*Y/((a*log Y)*(b*log Y)*(c*log Y))

/-- Logarithmic coordinates of shell windows enter the short-exponent range uniformly. -/
def H4 : Prop :=
  let boundary (n : ℕ) := (2:ℕ)^(2^n)
  let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
  let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
    1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
    scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
  let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
  ∀ T : ℝ, ∀ᶠ n : ℕ in atTop, ∀ u, win (boundary n) (boundary (n+1)) u →
    let Y := scale u
    let a := log u.1 / log Y
    let b := log u.2.1 / log Y
    let c := log u.2.2 / log Y
    T≤Y ∧ 1<Y ∧ angles a b c ∧ Y^a=u.1 ∧ Y^b=u.2.1 ∧ Y^c=u.2.2

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1.H1 := by
  intro hDistribution hSieve hDensity hWindow
  obtain ⟨R,hR,hMass⟩ := hSieve hDistribution
  have hP := hDensity (9/100) (1/10000) (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hMass.and hP)
  refine ⟨R,hR,?_⟩
  filter_upwards [hWindow T] with n hn
  intro u hu
  let Y := u.1*u.2.1*u.2.2
  let a := log u.1/log Y
  let b := log u.2.1/log Y
  let c := log u.2.2/log Y
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let K := 4*(6603/10000:ℝ)/(541/1000)
  obtain ⟨hTY,hY,hang,h1,h2,h3⟩ := hn u hu
  change T≤Y at hTY
  change 1<Y at hY
  change 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1 at hang
  change Y^a=u.1 at h1
  change Y^b=u.2.1 at h2
  change Y^c=u.2.2 at h3
  obtain ⟨hm,hp⟩ := hT Y hTY
  have hshift := hm a b c hang
  have hdensity := hp a b c hang.1 (by linarith [hang.2.2.1]) (by linarith [hang.2.2.2.1]) hang.2.2.2.2
  change (((box Y a b c).filter (fun t => (t.1*t.2.1*t.2.2-2).Prime)).card : ℝ) ≤
    ((box Y a b c).card:ℝ)*((K+1/10000)/log Y)+R*Y/(log Y)^6 at hshift
  change ((box Y a b c).card:ℝ) ≤ (1+1/10000)*Y/((a*log Y)*(b*log Y)*(c*log Y)) at hdensity
  have hpos := Real.log_pos hY
  have hypos : 0<Y := zero_lt_one.trans hY
  have ha : 0<a := by linarith [hang.1]
  have hb : 0<b := by linarith [hang.2.2.1]
  have hc : 0<c := by linarith [hang.2.2.2.1]
  have hk : 0≤K+1/10000 := by norm_num [K]
  have hcoef : (1+1/10000)*(K+1/10000)≤K+1/1000 := by norm_num [K]
  have hmain : ((1+1/10000)*Y/((a*log Y)*(b*log Y)*(c*log Y)))*((K+1/10000)/log Y) =
      ((1+1/10000)*(K+1/10000))*Y/(log Y*(a*log Y)*(b*log Y)*(c*log Y)) := by
    field_simp [ha.ne',hb.ne',hc.ne',hpos.ne'] <;> ring
  have h := hshift.trans (add_le_add
    (mul_le_mul_of_nonneg_right hdensity (div_nonneg hk hpos.le)) (le_refl _))
  rw [hmain] at h
  have hd : 0≤log Y*(a*log Y)*(b*log Y)*(c*log Y) := by positivity
  have hh := h.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hypos.le) hd) (le_refl _))
  have he (v : ℝ) : (log v/log Y)*log Y = log v := by field_simp [hpos.ne']
  dsimp only [box] at hh
  rw [h1,h2,h3] at hh
  simpa only [a,b,c,he] using hh

end OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1
