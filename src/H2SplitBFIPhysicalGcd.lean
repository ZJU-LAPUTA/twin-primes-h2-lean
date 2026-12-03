import H2BFISection80541
import H2SplitFouvryGruppRotation

/-! A power bound for the finite BFI (8.2) square on the rounded H2
scales after a common divisor shifts exponent from one axis to the other. -/

noncomputable section
open Real Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8

private theorem energy_of_four_margins (a : ℤ) (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v q r X : ℝ), 1 ≤ X →
      (v+q ≤ 1 ∧ v ≤ 1 ∧ v-r ≤ 1 ∧ v+2*q+r-1+1/100000 ≤ 1 ∧ q ≤ 1) →
      (27/10000 ≤ 1-2*v-q ∧ 27/10000 ≤ 2-5*v/2-4*q-r ∧
       27/10000 ≤ 2-5*v/2-3*q-r ∧ 27/10000 ≤ 3-3*v-4*q-r) →
      ∀ (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      (C : ℝ) ≤ 4*X^(v+q) → (D : ℝ) ≤ 2*X^v → (K : ℝ) ≤ 2*X^(v-r) →
      (H : ℝ) ≤ X^(v+2*q+r-1+1/100000) → (J : ℝ) ≤ 2*X^q →
      (∀ h j, ‖α h j‖ ≤ 1) →
      energy a C D K H J α ≤ A*X^(2*v+3*q-266/100000) := by
  let ε := (1/100000 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨A,hA,he⟩ := energy_four_term_bound a ha hε
  refine ⟨A*(4 : ℝ)^ε*(4*65536),by positivity,?_⟩
  intro v q r X hX hsizes hgap C D K H J α cB dB kB hB jB hw
  obtain ⟨hcSize,hvSize,hkSize,hhSize,hqSize⟩ := hsizes
  by_cases hem : C=0 ∨ D=0 ∨ K=0 ∨ H=0 ∨ J=0
  · rw [energy_empty _ _ _ _ _ _ _ hem]
    positivity
  push Not at hem
  obtain ⟨c0,d0,k0,h0,j0⟩ := hem
  let c := v+q
  let k := v-r
  let h := v+2*q+r-1+ε
  let t := 2*v+3*q-267/100000
  have hx := zero_lt_one.trans_le hX
  have pc : ∀ e : ℝ, X^e ≥ 0 := Real.rpow_nonneg hx.le
  have un (e : ℝ) (h' : e ≤ 1) : X^e ≤ X := (Real.rpow_le_rpow_of_exponent_le hX h').trans_eq
    (Real.rpow_one _)
  have c' : (C : ℝ) ≤ 4*X^c := cB
  have d' : (D : ℝ) ≤ 4*X^v := by linarith [pc v]
  have k' : (K : ℝ) ≤ 4*X^k := by dsimp [k]; linarith [pc (v-r)]
  have h' : (H : ℝ) ≤ 4*X^h := by dsimp [h,ε]; linarith [pc (v+2*q+r-1+1/100000)]
  have j' : (J : ℝ) ≤ 4*X^q := by linarith [pc q]
  have h2 : √(D : ℝ) ≤ 2*X^(v/2) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,d'.trans_eq ?_⟩
    rw [mul_pow,sq (X^(v/2)),← Real.rpow_add hx,show v/2+v/2=v by ring]
    ring
  have hb (f b : ℝ) (hf : f ≤ t) (hb : b ≤ 65536) :
      b*X^f ≤ 65536*X^t :=
    mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hX hf) (pc _) (by norm_num)
  obtain ⟨m1,m2,m3,m4⟩ := hgap
  have p1 : (C : ℝ)*D*K*H*J ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^c)*(4*X^v)*(4*X^k)*(4*X^h)*(4*X^q) := by gcongr
      _ = 1024*X^(c+v+k+h+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [c,k,h,t,ε]; linarith) (by norm_num)
  have p2 : (K : ℝ)*(H : ℝ)^2*(D*√(D : ℝ))*(J : ℝ)^3 ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^k)*(4*X^h)^2*((4*X^v)*(2*X^(v/2)))*(4*X^q)^3 := by gcongr
      _ = 32768*X^(k+h+h+v+v/2+q+q+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [k,h,t,ε]; linarith) (by norm_num)
  have p3 : (K : ℝ)*(H : ℝ)^2*(C*√(D : ℝ))*(J : ℝ) ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^k)*(4*X^h)^2*((4*X^c)*(2*X^(v/2)))*(4*X^q) := by gcongr
      _ = 2048*X^(k+h+h+c+v/2+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [k,h,c,t,ε]; linarith) (by norm_num)
  have p4 : (K : ℝ)^2*(H : ℝ)^3*J ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^k)^2*(4*X^h)^3*(4*X^q) := by gcongr
      _ = 4096*X^(k+k+h+h+h+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [k,h,t,ε]; linarith) (by norm_num)
  have pf : fourTerms C D K H J ≤ 4*65536*X^t := by
    apply (add_le_add (add_le_add (add_le_add p1 p2) p3) p4).trans_eq
    ring
  have sz {Y e : ℝ} (hy : Y ≤ 4*X^e) (ee : e ≤ 1) : Y ≤ 4*X :=
    hy.trans (mul_le_mul_of_nonneg_left (un _ ee) (by norm_num))
  apply (he (4*X) (by linarith) C D K H J α (Nat.pos_of_ne_zero c0) (Nat.pos_of_ne_zero d0)
    (Nat.pos_of_ne_zero k0) (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero j0)
    (sz c' (by dsimp [c]; linarith)) (sz d' (by linarith)) (sz k' (by dsimp [k]; linarith))
    (sz h' (by dsimp [h,ε]; linarith)) (sz j' (by linarith)) hw).trans
  apply (mul_le_mul_of_nonneg_left pf (by positivity)).trans_eq
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx.le]
  calc
    _ = (A*(4 : ℝ)^ε*(4*65536))*(X^ε*X^t) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx]
      congr 2
      dsimp [ε,t]; ring

/-- Moving a gcd from q to r improves the four margins by τ, 3τ, 2τ,
and 3τ respectively. This estimate includes end-of-cell constants in the
original Y parameters and applies before summation over the common divisor. -/
theorem energy_rounded_after_gcd (A₀ : ℤ) (hA₀ : A₀ ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, TwinH2.Dispersion.h2BoxAngles a b c →
      let u := min b c
      ∀ X N Q R : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        1 ≤ Q → Q ≤ 2*Y^(542/1000-u) → 1 ≤ R → R ≤ 2*Y^(u-1/1000) →
        let v := log N/log X
        let q := log Q/log X
        let r := log R/log X
        ∀ τ : ℝ, 0 ≤ τ → τ ≤ q →
        ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) →
          physicalEnergy A₀ v (q-τ) (r+τ) X α ≤ A*X^(2*v+3*(q-τ)-266/100000) := by
  obtain ⟨A,hA,hE⟩ := energy_of_four_margins A₀ hA₀
  refine ⟨A,hA,?_⟩
  filter_upwards [TwinH2.Dispersion.fg_rotated_actual_logs,
    TwinH2.Dispersion.fg_bfi_physical_power_margins,eventually_ge_atTop (2:ℝ)]
    with Y hl hm hY
  intro a b c hang
  dsimp only
  intro X N Q R hYX hX hN hN' hQ hQ' hR hR'
  let v := log N/log X
  let q := log Q/log X
  let r := log R/log X
  intro τ hτ hτq α hw
  have hX1 : 1 ≤ X := by linarith
  have hX0 := zero_lt_one.trans_le hX1
  have hr : 0 ≤ r := div_nonneg (log_nonneg hR) (log_nonneg hX1)
  have hq0 := zero_lt_one.trans_le hQ
  have hr0 := zero_lt_one.trans_le hR
  obtain ⟨hu,_,_,_⟩ := TwinH2.Dispersion.fg_min_long_data hang
  obtain ⟨hvl,hqU,hrU⟩ := hl a b c hang X N Q R hYX hX hN hN' hq0 hQ' hr0 hR'
  obtain ⟨m1,m2,m3,m4⟩ := hm a b c hang X N Q R hYX hX hN hN' hq0 hQ' hr0 hR'
  obtain ⟨hvl',hvu'⟩ := abs_le.mp hvl
  have hvU := (TwinH2.Dispersion.fg_min_long_data hang).2.1
  change q ≤ _ at hqU
  change r ≤ _ at hrU
  change v-_ ≤ _ at hvu'
  change τ ≤ q at hτq
  change _ ≤ 1-2*v-q at m1
  change _ ≤ 2-5*v/2-4*q-r at m2
  change _ ≤ 2-5*v/2-3*q-r at m3
  change _ ≤ 3-3*v-4*q-r at m4
  change physicalEnergy A₀ v (q-τ) (r+τ) X α ≤ _
  apply hE v (q-τ) (r+τ) X hX1
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Nat.floor_le (by positivity)
  · exact Nat.floor_le (by positivity)
  · exact (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans
      (by linarith [Real.rpow_nonneg hX0.le (v-(r+τ))])
  · exact Nat.floor_le (by positivity)
  · exact Nat.floor_le (by positivity)
  · exact hw

end TwinH2.BFISection8

#print axioms TwinH2.BFISection8.energy_rounded_after_gcd
