import H2BFISection8Energy
import H2BFISection8PowerAudit

/-! The complete BFI square, before the supremum in (8.2), saves
29/10000 in its exponent throughout the .541 C.3 rectangle. -/
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped BigOperators Classical
namespace TwinH2.BFISection8

theorem energy_empty (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ)
    (he : C=0 ∨ D=0 ∨ K=0 ∨ H=0 ∨ J=0) : energy a C D K H J α = 0 := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [energy]

theorem energy_0541_rectangle (a : ℤ) (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v q r X : ℝ), 390/1000 ≤ v → v ≤ 455/1000 →
      0 ≤ q → q ≤ 542/1000-v → 0 ≤ r → r ≤ v-1/1000 → 1 ≤ X →
      ∀ (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      (C : ℝ) ≤ 4*X^(v+q) → (D : ℝ) ≤ 2*X^v → (K : ℝ) ≤ 2*X^(v-r) →
      (H : ℝ) ≤ X^(v+2*q+r-1+1/100000) → (J : ℝ) ≤ 2*X^q →
      (∀ h j, ‖α h j‖ ≤ 1) →
      energy a C D K H J α ≤ A*X^(2*v+3*q-29/10000) := by
  let ε := (1/100000 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨A,hA,he⟩ := energy_four_term_bound a ha hε
  refine ⟨A*(4 : ℝ)^ε*(4*65536),by positivity,?_⟩
  intro v q r X hlo hhi hq0 hq hr0 hr hX C D K H J α cB dB kB hB jB hw
  by_cases hem : C=0 ∨ D=0 ∨ K=0 ∨ H=0 ∨ J=0
  · rw [energy_empty _ _ _ _ _ _ _ hem]
    positivity
  push Not at hem
  obtain ⟨c0,d0,k0,h0,j0⟩ := hem
  let c := v+q
  let k := v-r
  let h := v+2*q+r-1+ε
  let t := 2*v+3*q-291/100000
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
  obtain ⟨m1,m2,m3,m4⟩ := uniform_rectangle_margins hlo hhi hq hr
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

def physicalEnergy (a : ℤ) (v q r X : ℝ) (α : ℕ → ℕ → ℂ) : ℝ :=
  energy a ⌊4*X^(v+q)⌋₊ ⌊2*X^v⌋₊ ⌊X^(v-r)⌋₊
    ⌊X^(v+2*q+r-1+1/100000)⌋₊ ⌊2*X^q⌋₊ α

theorem energy_0541_full (a : ℤ) (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v q r X : ℝ), 390/1000 ≤ v → v ≤ 455/1000 →
      0 ≤ q → q ≤ 542/1000-v → 0 ≤ r → r ≤ v-1/1000 → 1 ≤ X →
      ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) →
      physicalEnergy a v q r X α ≤ A*X^(2*v+3*q-29/10000) := by
  obtain ⟨A,hA,h⟩ := energy_0541_rectangle a ha
  refine ⟨A,hA,fun v q r X hlo hhi hq0 hq hr0 hr hX α hw => ?_⟩
  have hx := zero_lt_one.trans_le hX
  apply h v q r X hlo hhi hq0 hq hr0 hr hX _ _ _ _ _ α
    (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) _
    (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) hw
  exact (Nat.floor_le (Real.rpow_nonneg hx.le _)).trans (by linarith [Real.rpow_nonneg hx.le (v-r)])

theorem normalized_0541_full (a : ℤ) (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v q r X : ℝ), 390/1000 ≤ v → v ≤ 455/1000 →
      0 ≤ q → q ≤ 542/1000-v → 0 ≤ r → r ≤ v-1/1000 → 1 ≤ X →
      ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) →
      X^(1/100000 : ℝ)*X^(1-v)*(X^q)^(-3/2 : ℝ)*(X^r)⁻¹*
        √(physicalEnergy a v q r X α) ≤ A*X^(1-r-144/100000) := by
  obtain ⟨A,hA,h⟩ := energy_0541_full a ha
  refine ⟨√A,Real.sqrt_pos.mpr hA,fun v q r X hlo hhi hq0 hq hr0 hr hX α hw => ?_⟩
  have hx := zero_lt_one.trans_le hX
  have hp := Real.sqrt_le_sqrt (h v q r X hlo hhi hq0 hq hr0 hr hX α hw)
  rw [Real.sqrt_mul hA.le,Real.sqrt_eq_rpow (X^(2*v+3*q-29/10000)),← Real.rpow_mul hx.le] at hp
  apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq
  rw [← Real.rpow_mul hx.le,← Real.rpow_neg hx.le]
  calc
    _ = √A*(X^(1/100000 : ℝ)*X^(1-v)*X^(q*(-3/2))*X^(-r)*
        X^((2*v+3*q-29/10000)*(1/2))) := by ring
    _ = _ := by simp only [← Real.rpow_add hx]; congr 2; ring

def rootEnergySet (a : ℤ) (v q r X : ℝ) : Set ℝ :=
  {w | ∃ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) ∧ w=√(physicalEnergy a v q r X α)}

theorem normalized_sup_0541 (a : ℤ) (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v q r X : ℝ), 390/1000 ≤ v → v ≤ 455/1000 →
      0 ≤ q → q ≤ 542/1000-v → 0 ≤ r → r ≤ v-1/1000 → 1 ≤ X →
      X^(1/100000 : ℝ)*X^(1-v)*(X^q)^(-3/2 : ℝ)*(X^r)⁻¹*
        sSup (rootEnergySet a v q r X) ≤ A*X^(1-r-144/100000) := by
  obtain ⟨A,hA,h⟩ := normalized_0541_full a ha
  refine ⟨A,hA,fun v q r X hlo hhi hq0 hq hr0 hr hX => ?_⟩
  let L := X^(1/100000 : ℝ)*X^(1-v)*(X^q)^(-3/2 : ℝ)*(X^r)⁻¹
  have hx := zero_lt_one.trans_le hX
  have hL : 0 < L := by dsimp [L]; positivity
  change L*sSup _ ≤ _
  rw [mul_comm L]
  apply (le_div_iff₀ hL).mp
  apply csSup_le
  · exact ⟨_,fun _ _ => 0,by simp,rfl⟩
  · rintro w ⟨α,hw,rfl⟩
    apply (le_div_iff₀ hL).mpr
    rw [mul_comm _ L]
    exact h v q r X hlo hhi hq0 hq hr0 hr hX α hw

#print axioms energy_empty
#print axioms energy_0541_rectangle
#print axioms energy_0541_full
#print axioms normalized_0541_full
#print axioms normalized_sup_0541
end TwinH2.BFISection8
