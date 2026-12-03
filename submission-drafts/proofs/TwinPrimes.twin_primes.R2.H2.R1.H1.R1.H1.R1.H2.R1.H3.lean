import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Upper-sieve estimates for ordered prime boxes. -/
-- Credit: @ZJU-LAPUTA
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twist (χ : ℕ →* ℂ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n * χ n, by simp⟩
theorem twist_convolution (χ : ℕ →* ℂ) (f g : ArithmeticFunction ℂ) :
    twist χ (f * g) = twist χ f * twist χ g := by
  ext n
  change (f * g) n * χ n = (twist χ f * twist χ g) n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have he := (Nat.mem_divisorsAntidiagonal.mp ha).1
  change f a.1 * g a.2 * χ n = (f a.1 * χ a.1) * (g a.2 * χ a.2)
  rw [← he, map_mul]
  ring
def OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
def WellFactorableOne (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  OrderOneAt Q weight ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → Q = A*B →
    ∃ f g : ArithmeticFunction ℂ, OrderOneAt A f ∧ OrderOneAt B g ∧ weight = f*g
private theorem orderOne_twist {Q : ℝ} {f : ArithmeticFunction ℂ} (hf : OrderOneAt Q f)
    (χ : ℕ →* ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) : OrderOneAt Q (twist χ f) := by
  constructor
  · intro n hn
    change f n * χ n = 0
    rw [hf.1 n hn, zero_mul]
  · intro n
    change ‖f n * χ n‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul (hf.2 n) (hχ n) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
theorem wellFactorable_twist {Q : ℝ} {weight : ArithmeticFunction ℂ} (h : WellFactorableOne Q weight)
    (χ : ℕ →* ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) : WellFactorableOne Q (twist χ weight) := by
  refine ⟨orderOne_twist h.1 χ hχ, ?_⟩
  intro A B hA hB hAB
  obtain ⟨f,g,hf,hg,he⟩ := h.2 A B hA hB hAB
  exact ⟨twist χ f, twist χ g, orderOne_twist hf χ hχ, orderOne_twist hg χ hχ,
    he ▸ twist_convolution χ f g⟩
noncomputable def primeSupportMask (S : Finset ℕ) : ℕ →* ℂ where
  toFun n := if n ≠ 0 ∧ n.primeFactors ⊆ S then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    by_cases hA : a.primeFactors ⊆ S <;> by_cases hB : b.primeFactors ⊆ S <;>
      simp [ha, hb, mul_ne_zero ha hb, Nat.primeFactors_mul ha hb, Finset.union_subset_iff, hA, hB]
theorem sieve_support_iff {P d : ℕ} (hP : Squarefree P) :
    d ∣ P ↔ Squarefree d ∧ d.primeFactors ⊆ P.primeFactors := by
  constructor
  · intro h
    exact ⟨hP.squarefree_of_dvd h, Nat.primeFactors_mono h hP.ne_zero⟩
  · rintro ⟨hd, hs⟩
    simpa only [Nat.prod_primeFactors_of_squarefree hd] using
      (Nat.prod_primeFactors_dvd_iff hP.ne_zero).mpr hs
theorem sieve_mask {P d : ℕ} (hP : Squarefree P) :
    (if d ∣ P then (1 : ℂ) else 0) =
      primeSupportMask P.primeFactors d * (if Squarefree d then 1 else 0) := by
  classical
  change _ = (if d ≠ 0 ∧ d.primeFactors ⊆ P.primeFactors then (1 : ℂ) else 0) * _
  simp only [sieve_support_iff hP]
  by_cases hd : Squarefree d
  · simp [hd, hd.ne_zero]
  · simp [hd]
noncomputable def valuationTwist {N : ℕ} [NeZero N] (q : ℕ) (j : ZMod N) : ℕ →* ℂ where
  toFun n := if n = 0 then 0 else ZMod.stdAddChar (j * (n.factorization q : ZMod N))
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp [ha, hb, Nat.factorization_mul ha hb, mul_add, AddChar.map_add_eq_mul]
theorem valuationTwist_bounded {N : ℕ} [NeZero N] (q : ℕ) (j : ZMod N) (n : ℕ) :
    ‖valuationTwist q j n‖ ≤ 1 := by
  by_cases h : n = 0 <;> simp [valuationTwist, h, ZMod.stdAddChar_apply, Circle.norm_coe]
theorem valuation_projection {N v k : ℕ} [NeZero N] (hv : v < N) (hk : k < N) :
    (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (j * ((v : ZMod N) - (k : ZMod N)))) =
      if v = k then 1 else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  have hinj : (v : ZMod N) = (k : ZMod N) ↔ v = k := by
    constructor
    · intro h
      simpa only [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hk] using congrArg ZMod.val h
    · exact fun h => congrArg (fun m : ℕ => (m : ZMod N)) h
  simp only [sub_eq_zero, hinj]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  by_cases he : v = k <;> simp [he, hN]
theorem valuation_projection_twist {N q d k : ℕ} [NeZero N] (hd : d ≠ 0)
    (hv : d.factorization q < N) (hk : k < N) :
    (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * valuationTwist q j d) =
      if d.factorization q = k then 1 else 0 := by
  have he (j : ZMod N) : -(j * (k : ZMod N)) + j * (d.factorization q : ZMod N) =
      j * ((d.factorization q : ZMod N) - (k : ZMod N)) := by ring
  simpa only [valuationTwist, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hd,
    ← AddChar.map_add_eq_mul, he] using (valuation_projection hv hk)
theorem valuation_discrepancy_bound {N q k : ℕ} [NeZero N] (s : Finset ℕ) (r : ℕ → ℂ)
    (hpos : ∀ d ∈ s, d ≠ 0) (hv : ∀ d ∈ s, d.factorization q < N) (hk : k < N)
    (E : ℝ) (h : ∀ j : ZMod N, ‖∑ d ∈ s, r d * valuationTwist q j d‖ ≤ E) :
    ‖∑ d ∈ s, r d * (if d.factorization q = k then (1:ℂ) else 0)‖ ≤ E := by
  have he :
      (∑ d ∈ s, r d * (if d.factorization q = k then (1:ℂ) else 0)) =
        (N:ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) *
          (∑ d ∈ s, r d * valuationTwist q j d) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    rw [← valuation_projection_twist (hpos d hd) (hv d hd) hk]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N:ℝ)⁻¹ * (∑ _j : ZMod N, E) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      simpa [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe] using h j
    _ = E := by simp [ZMod.card, nsmul_eq_mul, hN.ne']
def TwistedBound (s : Finset ℕ) (r : ℕ → ℂ) (E : ℝ) : Prop :=
  ∀ χ : ℕ →* ℂ, (∀ n, ‖χ n‖ ≤ 1) → ‖∑ d ∈ s, r d * χ d‖ ≤ E
private theorem twistedBound_exact {N q k : ℕ} [NeZero N] {s : Finset ℕ} {r : ℕ → ℂ} {E : ℝ}
    (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0) (hv : ∀ d ∈ s, d.factorization q < N)
    (hk : k < N) : TwistedBound s (fun d => r d * (if d.factorization q = k then 1 else 0)) E := by
  intro χ hχ
  have hj (j : ZMod N) : ‖∑ d ∈ s, (r d * χ d) * valuationTwist q j d‖ ≤ E := by
    have hnorm (n : ℕ) : ‖(χ * valuationTwist q j) n‖ ≤ 1 := by
      rw [MonoidHom.mul_apply, norm_mul]
      simpa using mul_le_mul (hχ n) (valuationTwist_bounded q j n) (norm_nonneg _)
        (by norm_num : (0:ℝ) ≤ 1)
    simpa only [MonoidHom.mul_apply, mul_assoc] using hr (χ * valuationTwist q j) hnorm
  have h := valuation_discrepancy_bound s (fun d => r d * χ d) hd hv hk E hj
  convert h using 2
  apply Finset.sum_congr rfl
  intro d _
  ring
private theorem twistedBound_square {N q : ℕ} [NeZero N] {s : Finset ℕ} {r : ℕ → ℂ} {E : ℝ}
    (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0) (hv : ∀ d ∈ s, d.factorization q < N)
    (hN : 1 < N) :
    TwistedBound s (fun d => r d * (if 2 ≤ d.factorization q then 1 else 0)) (3*E) := by
  have h0 := twistedBound_exact (q := q) (k := 0) hr hd hv (by omega)
  have h1 := twistedBound_exact (q := q) (k := 1) hr hd hv hN
  intro χ hχ
  let F (k : ℕ) := ∑ d ∈ s, (r d * (if d.factorization q = k then 1 else 0)) * χ d
  let T := ∑ d ∈ s, r d * χ d
  have he :
      (∑ d ∈ s, (r d * (if 2 ≤ d.factorization q then 1 else 0)) * χ d) = T - F 0 - F 1 := by
    dsimp only [T, F]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases hzero : d.factorization q = 0
    · simp [hzero]
    by_cases hone : d.factorization q = 1
    · simp [hone]
    have htwo : 2 ≤ d.factorization q := by omega
    simp [hzero, hone, htwo]
  have ht : ‖T‖ ≤ E := hr χ hχ
  have hz : ‖F 0‖ ≤ E := h0 χ hχ
  have ho : ‖F 1‖ ≤ E := h1 χ hχ
  rw [he]
  calc
    ‖T - F 0 - F 1‖ ≤ ‖T - F 0‖ + ‖F 1‖ := norm_sub_le _ _
    _ ≤ ‖T‖ + ‖F 0‖ + ‖F 1‖ := by linarith only [norm_sub_le T (F 0)]
    _ ≤ 3*E := by linarith
noncomputable def restrictSquares (ps : List ℕ) (r : ℕ → ℂ) : ℕ → ℂ :=
  ps.foldr (fun q f d => f d * (if 2 ≤ d.factorization q then 1 else 0)) r
theorem square_divisor_discrepancy {N : ℕ} [NeZero N] (ps : List ℕ) {s : Finset ℕ}
    {r : ℕ → ℂ} {E : ℝ} (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0)
    (hv : ∀ q ∈ ps, ∀ d ∈ s, d.factorization q < N) (hN : 1 < N) :
    TwistedBound s (restrictSquares ps r) ((3:ℝ)^ps.length * E) := by
  induction ps with
  | nil => simpa [restrictSquares] using hr
  | cons q ps ih =>
    have ih' := ih (fun p hp d hds => hv p (List.mem_cons_of_mem q hp) d hds)
    have h := twistedBound_square ih' hd (hv q List.mem_cons_self) hN
    convert h using 1 <;> simp [restrictSquares, pow_succ]
    ring
private theorem square_dvd_iff {b d : ℕ} (hb : Squarefree b) (hd : d ≠ 0) :
    b^2 ∣ d ↔ ∀ p ∈ b.primeFactors, 2 ≤ d.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb.ne_zero) hd]
  have hval {p : ℕ} (hp : p ∈ b.primeFactors) : b.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hb (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hp).2.1
  constructor
  · intro h p hp
    simpa [Nat.factorization_pow, Finsupp.smul_apply, hval hp, two_nsmul] using h p
  · intro h p
    by_cases hp : p ∈ b.primeFactors
    · simpa [Nat.factorization_pow, Finsupp.smul_apply, hval hp, two_nsmul] using h p hp
    · have hzero : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
          (by simpa only [Nat.support_factorization] using hp)
      simp [Nat.factorization_pow, Finsupp.smul_apply, hzero]
private theorem restrictSquares_apply (ps : List ℕ) (r : ℕ → ℂ) (d : ℕ) :
    restrictSquares ps r d = r d * (if ∀ p ∈ ps, 2 ≤ d.factorization p then 1 else 0) := by
  induction ps with
  | nil => simp [restrictSquares]
  | cons q ps ih =>
    change restrictSquares ps r d * _ = _
    rw [ih]
    by_cases hq : 2 ≤ d.factorization q <;> by_cases hs : ∀ p ∈ ps, 2 ≤ d.factorization p <;>
      simp [hq, hs]
theorem squarefree_multiplier_bound {N b : ℕ} [NeZero N] {s : Finset ℕ} {r : ℕ → ℂ} {E : ℝ}
    (hb : Squarefree b) (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0)
    (hv : ∀ q ∈ b.primeFactors, ∀ d ∈ s, d.factorization q < N) (hN : 1 < N) :
    TwistedBound s (fun d => r d * (if b^2 ∣ d then 1 else 0)) ((3:ℝ)^b.primeFactors.card * E) := by
  classical
  have h := square_divisor_discrepancy b.primeFactors.toList hr hd
    (fun q hq => hv q (by simpa using hq)) hN
  intro χ hχ
  have he : (∑ d ∈ s, (r d * (if b^2 ∣ d then 1 else 0)) * χ d) =
      ∑ d ∈ s, restrictSquares b.primeFactors.toList r d * χ d := by
    apply Finset.sum_congr rfl
    intro d hds
    simp [square_dvd_iff hb (hd d hds), restrictSquares_apply]
  rw [he]
  simpa using h χ hχ
theorem restricted_wu_error {b : ℕ} {Q E : ℝ} {s : Finset ℕ}
    (S : Finset ℕ) (weight : ArithmeticFunction ℂ) (Δ : ℕ → ℂ) (hweight : WellFactorableOne Q weight)
    (hW : ∀ f : ArithmeticFunction ℂ, WellFactorableOne Q f → ‖∑ d ∈ s, f d * Δ d‖ ≤ E)
    (hb : Squarefree b) (hd : ∀ d ∈ s, d ≠ 0) :
    ‖∑ d ∈ s, ((weight d * primeSupportMask S d) * Δ d) *
        (if b^2 ∣ d then 1 else 0)‖ ≤ (3:ℝ)^b.primeFactors.card * E := by
  have hm (n : ℕ) : ‖primeSupportMask S n‖ ≤ 1 := by
    change ‖(if n ≠ 0 ∧ n.primeFactors ⊆ S then (1:ℂ) else 0)‖ ≤ 1
    split <;> norm_num
  have ht := wellFactorable_twist hweight (primeSupportMask S) hm
  have hr : TwistedBound s (fun d => (weight d * primeSupportMask S d) * Δ d) E := by
    intro χ hχ
    have he := hW _ (wellFactorable_twist ht χ hχ)
    calc
      _ = ‖∑ d ∈ s, twist χ (twist (primeSupportMask S) weight) d * Δ d‖ := by
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        change (weight d * primeSupportMask S d * Δ d) * χ d =
          ((weight d * primeSupportMask S d) * χ d) * Δ d
        ring
      _ ≤ E := he
  let N := s.sup id + 2
  have hN : 1 < N := by dsimp [N]; omega
  let _ : NeZero N := ⟨by omega⟩
  have hv (q : ℕ) (_ : q ∈ b.primeFactors) (d : ℕ) (hds : d ∈ s) : d.factorization q < N := by
    have hle : d ≤ s.sup id := Finset.le_sup (f := id) hds
    have hlt := Nat.factorization_lt q (hd d hds)
    dsimp [N]
    omega
  have h := squarefree_multiplier_bound hb hr hd hv hN
  simpa using h (1 : ℕ →* ℂ) (by intro n; simp)
private theorem floorRoot_two_eq_one (d : ℕ) : Nat.floorRoot 2 d = 1 ↔ Squarefree d := by
  constructor
  · intro he b hb
    have hd : b ∣ Nat.floorRoot 2 d := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [pow_two] using hb)
    rw [he] at hd
    exact isUnit_iff_dvd_one.mpr hd
  · intro h
    apply Nat.isUnit_iff.mp
    exact h _ (by simpa [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := d)))
theorem squarefree_moebius_sum {d D : ℕ} (hd : d ≠ 0) (hD : d ≤ D) :
    (∑ b ∈ (Icc 1 D).filter (fun b => b^2 ∣ d), ArithmeticFunction.moebius b) =
      if Squarefree d then 1 else 0 := by
  let z := Nat.floorRoot 2 d
  have hz : z ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hd⟩
  have hzd : z ∣ d := (dvd_pow_self z (by decide : 2 ≠ 0)).trans Nat.floorRoot_pow_dvd
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hzd).trans hD
  have hs : (Icc 1 D).filter (fun b => b^2 ∣ d) = z.divisors := by
    ext b
    constructor
    · intro hb
      exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (mem_filter.mp hb).2, hz⟩
    · intro hb
      have h := (Nat.mem_divisors.mp hb).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h).trans hle⟩, Nat.pow_dvd_iff_dvd_floorRoot.mpr h⟩
  rw [hs, ← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]
  simp only [z, floorRoot_two_eq_one]
private theorem complex_squarefree_mask {d D : ℕ} (hd : d ≠ 0) (hD : d ≤ D) :
    (if Squarefree d then (1:ℂ) else 0) = ∑ b ∈ Icc 1 D,
      (ArithmeticFunction.moebius b : ℂ) * (if b^2 ∣ d then 1 else 0) := by
  have he : ((∑ b ∈ (Icc 1 D).filter (fun b => b^2 ∣ d), ArithmeticFunction.moebius b : ℤ) : ℂ) =
      (if Squarefree d then 1 else 0) := by
    rw [squarefree_moebius_sum hd hD]
    split <;> norm_num
  rw [← he, Int.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b^2 ∣ d <;> simp [h]
theorem sieve_discrepancy_expansion {P D : ℕ} (hP : Squarefree P) (s : Finset ℕ) (r : ℕ → ℂ)
    (hd : ∀ d ∈ s, d ≠ 0) (hD : ∀ d ∈ s, d ≤ D) :
    (∑ d ∈ s, r d * (if d ∣ P then (1:ℂ) else 0)) =
      ∑ b ∈ Icc 1 D, (ArithmeticFunction.moebius b : ℂ) *
        (∑ d ∈ s, (r d * primeSupportMask P.primeFactors d) * (if b^2 ∣ d then 1 else 0)) := by
  calc
    _ = ∑ d ∈ s, ∑ b ∈ Icc 1 D, (ArithmeticFunction.moebius b : ℂ) *
        ((r d * primeSupportMask P.primeFactors d) * (if b^2 ∣ d then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro d hds
      rw [sieve_mask hP, complex_squarefree_mask (hd d hds) (hD d hds), ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
theorem large_square_tail {H D : ℕ} (hH : 0 < H) (hHD : H ≤ D)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (R : ℕ → ℝ)
    (hR : ∀ n : ℕ, 1 ≤ n → n ≤ D → R n ≤ A/(n:ℝ) + B) :
    (∑ b ∈ Ioc H D, ∑ m ∈ Icc 1 (D/b^2), R (b^2*m)) ≤
      (A*(1+log (D:ℝ))+B*(D:ℝ))/(H:ℝ) := by
  have hD : 1 ≤ D := by omega
  have hlog : 0 ≤ log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  let C : ℝ := A*(1+log (D:ℝ))+B*(D:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hharm : (∑ m ∈ Icc 1 D, (m:ℝ)⁻¹) ≤ 1+log (D:ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log D
  have hrow (b : ℕ) (hb : b ∈ Ioc H D) :
      (∑ m ∈ Icc 1 (D/b^2), R (b^2*m)) ≤ C*((b:ℝ)^2)⁻¹ := by
    have hbpos : 0 < b := hH.trans (Finset.mem_Ioc.mp hb).1
    have hbr : 0 < (b:ℝ) := by exact_mod_cast hbpos
    let M := D/b^2
    have hmul : M*b^2 ≤ D := Nat.div_mul_le_self D (b^2)
    have hM : (M:ℝ) ≤ (D:ℝ)*((b:ℝ)^2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hbr)]
      exact_mod_cast hmul
    have hmSum : (∑ m ∈ Icc 1 M, (m:ℝ)⁻¹) ≤ 1+log (D:ℝ) := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hharm
      intro m hm
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
        (Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
    calc
      _ ≤ ∑ m ∈ Icc 1 M, ((A*((b:ℝ)^2)⁻¹)*(m:ℝ)⁻¹+B) := by
        apply Finset.sum_le_sum
        intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hmle := (Nat.mul_le_mul_right (b^2) (Finset.mem_Icc.mp hm).2).trans hmul
        have hr := hR (b^2*m) (Nat.mul_pos (pow_pos hbpos _) hm1) (by simpa [mul_comm] using hmle)
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hr
      _ = (A*((b:ℝ)^2)⁻¹)*(∑ m ∈ Icc 1 M, (m:ℝ)⁻¹)+B*(M:ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]
      _ ≤ (A*((b:ℝ)^2)⁻¹)*(1+log (D:ℝ))+B*((D:ℝ)*((b:ℝ)^2)⁻¹) :=
        add_le_add (mul_le_mul_of_nonneg_left hmSum (by positivity)) (mul_le_mul_of_nonneg_left hM hB)
      _ = _ := by dsimp [C]; ring
  calc
    _ ≤ ∑ b ∈ Ioc H D, C*((b:ℝ)^2)⁻¹ := Finset.sum_le_sum hrow
    _ = C*(∑ b ∈ Ioc H D, ((b:ℝ)^2)⁻¹) := (Finset.mul_sum ..).symm
    _ ≤ C*(H:ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hH.ne' hHD).trans (sub_le_self _ (by positivity))
    _ = _ := (div_eq_mul_inv _ _).symm
private theorem moebius_norm_mul_le (b : ℕ) (z : ℂ) :
    ‖(ArithmeticFunction.moebius b : ℂ) * z‖ ≤ ‖z‖ := by
  rcases ArithmeticFunction.moebius_eq_or b with h | h | h <;> simp [h]
private theorem square_row_le {b D : ℕ} (hb : 0 < b) (s : Finset ℕ) (r : ℕ → ℂ)
    (R : ℕ → ℝ) (hr : ∀ n, ‖r n‖ ≤ R n)
    (hd : ∀ d ∈ s, d ≠ 0) (hD : ∀ d ∈ s, d ≤ D) :
    ‖∑ d ∈ s, r d * (if b^2 ∣ d then (1:ℂ) else 0)‖ ≤
      ∑ m ∈ Icc 1 (D/b^2), R (b^2*m) := by
  classical
  let u := s.filter (fun d => b^2 ∣ d)
  let T := (Icc 1 (D/b^2)).image (fun m => b^2*m)
  have he : (∑ d ∈ s, r d * (if b^2 ∣ d then (1:ℂ) else 0)) = ∑ d ∈ u, r d := by
    dsimp only [u]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : b^2 ∣ d <;> simp [h]
  have hsub : u ⊆ T := by
    intro d hdu
    obtain ⟨hds,m,rfl⟩ := Finset.mem_filter.mp hdu
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hd _ hds (by simp [h]))
    have hmle : m ≤ D/b^2 :=
      (Nat.le_div_iff_mul_le (pow_pos hb _)).mpr (by simpa [mul_comm] using hD _ hds)
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm,hmle⟩, rfl⟩
  rw [he]
  calc
    _ ≤ ∑ d ∈ u, ‖r d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ T, ‖r d‖ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∑ m ∈ Icc 1 (D/b^2), ‖r (b^2*m)‖ :=
      Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hb _) h)
    _ ≤ _ := Finset.sum_le_sum (fun m _ => hr _)
theorem signed_sieve_error {P H D : ℕ} {Q E A B : ℝ} (hP : Squarefree P)
    (hH : 0 < H) (hHD : H ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ≠ 0) (hD : ∀ d ∈ s, d ≤ D)
    (weight : ArithmeticFunction ℂ) (Δ : ℕ → ℂ) (hweight : WellFactorableOne Q weight)
    (hW : ∀ f : ArithmeticFunction ℂ, WellFactorableOne Q f → ‖∑ d ∈ s, f d * Δ d‖ ≤ E)
    (hR : ∀ n : ℕ, 1 ≤ n → n ≤ D → ‖Δ n‖ ≤ A/(n:ℝ)+B) :
    ‖∑ d ∈ s, (weight d * Δ d) * (if d ∣ P then (1:ℂ) else 0)‖ ≤
      (∑ b ∈ Icc 1 H, (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0))*E +
      (A*(1+log (D:ℝ))+B*(D:ℝ))/(H:ℝ) := by
  classical
  let r (d : ℕ) := (weight d * primeSupportMask P.primeFactors d) * Δ d
  let T (b : ℕ) := ∑ d ∈ s, r d * (if b^2 ∣ d then (1:ℂ) else 0)
  let V (b : ℕ) := (ArithmeticFunction.moebius b : ℂ) * T b
  have hr (d : ℕ) : ‖r d‖ ≤ ‖Δ d‖ := by
    have hmask : ‖primeSupportMask P.primeFactors d‖ ≤ 1 := by
      change ‖(if d ≠ 0 ∧ d.primeFactors ⊆ P.primeFactors then (1:ℂ) else 0)‖ ≤ 1
      split <;> norm_num
    dsimp only [r]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (1*1)*‖Δ d‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hweight.1.2 d) hmask (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = _ := by ring
  have hsmall (b : ℕ) : ‖V b‖ ≤ (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0)*E := by
    by_cases hb : Squarefree b
    · rw [if_pos hb]
      exact (moebius_norm_mul_le b (T b)).trans (restricted_wu_error P.primeFactors weight Δ hweight hW hb hd)
    · simp [hb, V, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb]
  have hlarge (b : ℕ) (hb : b ∈ Ioc H D) :
      ‖V b‖ ≤ ∑ m ∈ Icc 1 (D/b^2), ‖Δ (b^2*m)‖ :=
    (moebius_norm_mul_le b (T b)).trans (square_row_le (hH.trans (mem_Ioc.mp hb).1) s r _ hr hd hD)
  have he : (∑ d ∈ s, (weight d * Δ d) * (if d ∣ P then (1:ℂ) else 0)) = ∑ b ∈ Icc 1 D, V b := by
    rw [sieve_discrepancy_expansion hP s _ hd hD]
    simp only [V, T, r, mul_left_comm, mul_comm]
  have hsplit : Icc 1 D = Icc 1 H ∪ Ioc H D := by
    ext b
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 1 H) (Ioc H D) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (not_lt_of_ge (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1)
  rw [he, hsplit, Finset.sum_union hdisj, Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hsmall b))
    ((norm_sum_le _ _).trans ((Finset.sum_le_sum hlarge).trans (large_square_tail hH hHD hA hB _ hR))))
theorem squarefree_loss_bound (H : ℕ) :
    (∑ b ∈ Icc 1 H, (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0)) ≤ (H:ℝ)^3 := by
  have hpoint (b : ℕ) (hb : b ∈ Icc 1 H) :
      (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0) ≤ (H:ℝ)^2 := by
    have hpow : (2:ℕ)^b.primeFactors.card ≤ H := by
      calc
        _ = ∏ _p ∈ b.primeFactors, (2:ℕ) := by simp
        _ ≤ ∏ p ∈ b.primeFactors, p :=
          Finset.prod_le_prod' (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
        _ ≤ b := Nat.le_of_dvd (mem_Icc.mp hb).1 (Nat.prod_primeFactors_dvd b)
        _ ≤ H := (mem_Icc.mp hb).2
    split_ifs
    · calc
        _ ≤ ((2:ℝ)^2)^b.primeFactors.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = ((2:ℝ)^b.primeFactors.card)^2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpow) _
    · positivity
  calc
    _ ≤ ∑ _b ∈ Icc 1 H, (H:ℝ)^2 := Finset.sum_le_sum hpoint
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]; ring
noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
noncomputable def boxTriples (Y a b c : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (boxPrimes (Y^a)).product ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
def tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2
noncomputable def primeBoxDiscrepancy (Y a b c : ℝ) (d : ℕ) : ℂ := by
  classical
  let triples := boxTriples Y a b c
  exact ((triples.filter (fun t => tripleProduct t % d = 2 % d)).card : ℂ) -
    ((triples.filter (fun t => (tripleProduct t).Coprime d)).card : ℂ)/(d.totient : ℂ)
private def tripleList (t : ℕ × ℕ × ℕ) : List ℕ := [t.1,t.2.1,t.2.2]
private theorem tripleList_injective : Function.Injective tripleList := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  simpa [tripleList] using h
theorem triple_fibre_card_le_six (s : Finset (ℕ × ℕ × ℕ))
    (hprime : ∀ t ∈ s, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime) (m : ℕ) :
    (s.filter (fun t => tripleProduct t = m)).card ≤ 6 := by
  classical
  let u := s.filter (fun t => tripleProduct t = m)
  change u.card ≤ 6
  have hperm (t : ℕ × ℕ × ℕ) (ht : t ∈ u) : (tripleList t).Perm m.primeFactorsList := by
    obtain ⟨hs,hm⟩ := mem_filter.mp ht
    obtain ⟨ha,hb,hc⟩ := hprime t hs
    apply Nat.primeFactorsList_unique
    · simpa [tripleList,tripleProduct,mul_assoc] using hm
    · intro p hp
      simp only [tripleList,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
  by_cases hu : u.Nonempty
  · obtain ⟨t,ht⟩ := hu
    have hlen : m.primeFactorsList.length = 3 := by simpa [tripleList] using (hperm t ht).length_eq.symm
    calc
      _ ≤ m.primeFactorsList.permutations.toFinset.card :=
        Finset.card_le_card_of_injOn tripleList
          (fun v hv => List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm v hv)))
          tripleList_injective.injOn
      _ ≤ m.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = 6 := by rw [List.length_permutations, hlen]; decide
  · simp [Finset.not_nonempty_iff_eq_empty.mp hu]
theorem triple_residue_card_le (s : Finset (ℕ × ℕ × ℕ))
    (hprime : ∀ t ∈ s, t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime)
    {L : ℕ} (hL : ∀ t ∈ s, tripleProduct t ≤ L) (d r : ℕ) :
    (s.filter (fun t => tripleProduct t % d = r % d)).card ≤ (L/d+1)*6 := by
  classical
  let u := s.filter (fun t => tripleProduct t % d = r % d)
  let f (t : ℕ × ℕ × ℕ) := tripleProduct t / d
  change u.card ≤ _
  have hmap : ∀ t ∈ u, f t ∈ range (L/d+1) := fun t ht =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hL t (mem_filter.mp ht).1)))
  by_contra! h
  have hn : (range (L/d+1)).card * 6 < u.card := by simpa using h
  obtain ⟨k,_,hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hn
  have hsub : u.filter (fun t => f t = k) ⊆ s.filter (fun t => tripleProduct t = r % d + d*k) := by
    intro t ht
    obtain ⟨htu,hk'⟩ := mem_filter.mp ht
    obtain ⟨hts,hmod⟩ := mem_filter.mp htu
    refine mem_filter.mpr ⟨hts, ?_⟩
    calc
      tripleProduct t = tripleProduct t % d + d*f t := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hmod,hk']
  exact (not_lt_of_ge ((Finset.card_le_card hsub).trans (triple_fibre_card_le_six s hprime _))) hk
theorem primeBoxDiscrepancy_trivial (Y a b c : ℝ) {L : ℕ}
    (hL : ∀ t ∈ boxTriples Y a b c, tripleProduct t ≤ L) (d : ℕ) :
    ‖primeBoxDiscrepancy Y a b c d‖ ≤ (((L/d+1)*6 : ℕ):ℝ) +
      ((boxTriples Y a b c).card:ℝ)/(d.totient:ℝ) := by
  classical
  let s := boxTriples Y a b c
  have hprime (t : ℕ × ℕ × ℕ) (ht : t ∈ s) : t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime := by
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    exact ⟨(mem_filter.mp h1).2.2,(mem_filter.mp h2).2.2,(mem_filter.mp h3).2.2⟩
  have hcount := triple_residue_card_le s hprime hL d 2
  have hcop := Finset.card_filter_le s (fun t => (tripleProduct t).Coprime d)
  unfold primeBoxDiscrepancy
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div, Complex.norm_natCast]
  exact add_le_add (by exact_mod_cast hcount)
    (div_le_div_of_nonneg_right (by exact_mod_cast hcop) (Nat.cast_nonneg _))
private theorem boxTripleProduct_le {Y a b c : ℝ} (hY : 0 < Y) (hsum : a+b+c = 1)
    (t : ℕ × ℕ × ℕ) (ht : t ∈ boxTriples Y a b c) : (tripleProduct t : ℝ) ≤ 8*Y := by
  have hbnd {u : ℝ} (hu : 0 ≤ u) {p : ℕ} (hp : p ∈ boxPrimes u) : (p:ℝ) ≤ 2*u := by
    have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    exact (by exact_mod_cast hi : (p:ℝ) ≤ (⌊2*u⌋₊:ℝ)).trans (Nat.floor_le (by positivity))
  obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
  obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
  have ha' := hbnd (Real.rpow_nonneg hY.le a) h1
  have hb' := hbnd (Real.rpow_nonneg hY.le b) h2
  have hc' := hbnd (Real.rpow_nonneg hY.le c) h3
  have he : Y^a*Y^b*Y^c = Y := by rw [← Real.rpow_add hY, ← Real.rpow_add hY, hsum, Real.rpow_one]
  unfold tripleProduct
  push_cast
  calc
    _ ≤ (2*Y^a)*(2*Y^b)*(2*Y^c) := by gcongr
    _ = 8*(Y^a*Y^b*Y^c) := by ring
    _ = _ := by rw [he]
theorem primeBoxDiscrepancy_at_scale {Y a b c : ℝ} (hY : 0 < Y) (hsum : a+b+c = 1)
    {d : ℕ} (hd : 0 < d) :
    ‖primeBoxDiscrepancy Y a b c d‖ ≤ 6*(8*Y/(d:ℝ)+1) +
      ((boxTriples Y a b c).card:ℝ)/(d.totient:ℝ) := by
  let L := ⌊8*Y⌋₊
  have hL (t : ℕ × ℕ × ℕ) (ht : t ∈ boxTriples Y a b c) : tripleProduct t ≤ L :=
    Nat.le_floor (boxTripleProduct_le hY hsum t ht)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hcast : ((L/d : ℕ):ℝ) ≤ 8*Y/(d:ℝ) := by
    apply (le_div_iff₀ hd').mpr
    calc
      _ ≤ (L:ℝ) := by exact_mod_cast Nat.div_mul_le_self L d
      _ ≤ _ := Nat.floor_le (by positivity)
  refine (primeBoxDiscrepancy_trivial Y a b c hL d).trans (add_le_add ?_ le_rfl)
  push_cast
  linarith
private theorem prime_product_ratio_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card+1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hp2 := hs p (mem_insert_self p s)
    have hs' (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hcard : s.card ≤ p-2 := by
      calc
        _ ≤ (Ico 2 p).card := Finset.card_le_card (fun q h => mem_Ico.mpr ⟨hs' q h, hmax q h⟩)
        _ = _ := Nat.card_Ico 2 p
    have hfactor : p*(s.card+1) ≤ (s.card+2)*(p-1) := by
      have hpred : p-1+1 = p := by omega
      calc
        _ = (p-1)*(s.card+1)+(s.card+1) := by nth_rw 1 [← hpred]; ring
        _ ≤ (p-1)*(s.card+1)+(p-1) := Nat.add_le_add_left (by omega) _
        _ = _ := by ring
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    calc
      _ ≤ p*((s.card+1)*∏ q ∈ s, (q-1)) := Nat.mul_le_mul_left p (ih hs')
      _ = (p*(s.card+1))*∏ q ∈ s, (q-1) := by ring
      _ ≤ ((s.card+2)*(p-1))*∏ q ∈ s, (q-1) := Nat.mul_le_mul_right _ hfactor
      _ = _ := by ring
theorem le_log_mul_totient {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) :
    d ≤ (Nat.log 2 D + 1)*d.totient := by
  let s := d.primeFactors
  have hp (p : ℕ) (h : p ∈ s) : 2 ≤ p := (Nat.mem_primeFactors.mp h).1.two_le
  have hpos : 0 < ∏ p ∈ s, (p-1) := Finset.prod_pos (fun p h => by have := hp p h; omega)
  have hd' : d ≤ (s.card+1)*d.totient := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      _ = d.totient * ∏ p ∈ s, p := (Nat.totient_mul_prod_primeFactors d).symm
      _ ≤ d.totient * ((s.card+1)*∏ p ∈ s, (p-1)) := Nat.mul_le_mul_left _ (prime_product_ratio_bound s hp)
      _ = _ := by ring
  have hpow : 2^s.card ≤ D := by
    calc
      _ = ∏ _p ∈ s, 2 := by simp
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod' hp
      _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d)
      _ ≤ _ := hD
  have hk := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : D ≠ 0)).mpr hpow
  exact hd'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1))
theorem primeBoxDiscrepancy_majorant {Y a b c : ℝ} (hY : 0 < Y) (hsum : a+b+c = 1)
    {d D : ℕ} (hd : 0 < d) (hD : d ≤ D) :
    ‖primeBoxDiscrepancy Y a b c d‖ ≤
      (48*Y+((boxTriples Y a b c).card:ℝ)*((Nat.log 2 D:ℝ)+1))/(d:ℝ)+6 := by
  let M : ℝ := (boxTriples Y a b c).card
  let K : ℝ := (Nat.log 2 D:ℝ)+1
  have hdn : 0 < (d:ℝ) := by exact_mod_cast hd
  have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hratio : (d:ℝ) ≤ K*(d.totient:ℝ) := by dsimp only [K]; exact_mod_cast le_log_mul_totient hd hD
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hdiv : M/(d.totient:ℝ) ≤ (M*K)/(d:ℝ) := by
    apply (div_le_div_iff₀ hphi hdn).mpr
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hratio hM
  calc
    _ ≤ 6*(8*Y/(d:ℝ)+1) + M/(d.totient:ℝ) := primeBoxDiscrepancy_at_scale hY hsum hd
    _ ≤ 6*(8*Y/(d:ℝ)+1) + (M*K)/(d:ℝ) := add_le_add le_rfl hdiv
    _ = _ := by dsimp only [M,K]; ring
end TwinH2
end
section
open Real Filter Finset
open scoped Topology BigOperators
namespace TwinH2
theorem boxPrimes_card_le_twice {u : ℝ} (hu : 0 ≤ u) :
    ((boxPrimes u).card : ℝ) ≤ 2*u := by
  calc
    _ ≤ ((Finset.Icc 1 ⌊2*u⌋₊).card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 ⌊2*u⌋₊) _)
    _ = (⌊2*u⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by positivity)
theorem boxTriples_card_le_eight {Y a b c : ℝ} (hY : 0 < Y) (hs : a+b+c=1) :
    ((boxTriples Y a b c).card : ℝ) ≤ 8*Y := by
  have hcard₁ := Finset.card_product (boxPrimes (Y^a)) ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
  have hcard₂ := Finset.card_product (boxPrimes (Y^b)) (boxPrimes (Y^c))
  change (boxTriples Y a b c).card = _ at hcard₁
  change ((boxPrimes (Y^b)).product (boxPrimes (Y^c))).card = _ at hcard₂
  rw [hcard₂] at hcard₁
  rw [hcard₁, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ (2*Y^a)*((2*Y^b)*(2*Y^c)) := by
      gcongr
      · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
      · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
      · exact boxPrimes_card_le_twice (Real.rpow_nonneg hY.le _)
    _ = 8*Y := by
      calc
        _ = 8*(Y^a*Y^b*Y^c) := by ring
        _ = _ := by rw [← Real.rpow_add hY,← Real.rpow_add hY,hs,Real.rpow_one]
theorem logarithmic_cutoff_bounds {t : ℝ} (ht : 2 ≤ t) :
    0 < ⌊t^8⌋₊ ∧ (⌊t^8⌋₊ : ℝ) ≤ t^8 ∧ t^8/2 ≤ (⌊t^8⌋₊ : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hpow : (2:ℝ) ≤ t^8 := by
    calc (2:ℝ) ≤ 2^8 := by norm_num
         _ ≤ t^8 := pow_le_pow_left₀ (by norm_num) ht _
  have hlo := Nat.lt_floor_add_one (t^8)
  have hh : t^8/2 ≤ (⌊t^8⌋₊ : ℝ) := by linarith
  refine ⟨?_,Nat.floor_le (pow_nonneg ht0.le _),hh⟩
  have hp : (0:ℝ) < (⌊t^8⌋₊ : ℝ) := (by positivity : 0 < t^8/2).trans_le hh
  exact_mod_cast hp
theorem logarithmic_cutoff_le_level {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ Y : ℝ in atTop, ⌊(log Y)^8⌋₊ ≤ ⌊Y^θ⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ) hθ).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with Y hh hY
  apply Nat.floor_mono
  have hh' : |(log Y)^8| ≤ Y^θ := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Y) θ),one_mul] using hh
  exact (le_abs_self _).trans hh'
theorem square_error_log_budget {Y B M C : ℝ} {D : ℕ}
    (hY : 1 ≤ Y) (ht : 2 ≤ log Y) (hB : 0 ≤ B) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hMB : M ≤ B*Y) (hD1 : 1 ≤ D) (hDY : (D:ℝ) ≤ Y) :
    let H := ⌊(log Y)^8⌋₊
    (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) *
        (C*Y/(log Y)^30) +
      ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
      ≤ (C+204+4*B*(1/log 2+1))*Y/(log Y)^6 := by
  let t := log Y
  let k : ℝ := 1/log 2+1
  let H := ⌊t^8⌋₊
  have ht2 : 2 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hY0 : 0 < Y := by linarith
  have hL : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨hH,hHup,hHlo⟩ := logarithmic_cutoff_bounds ht2
  change 0 < H at hH
  change (H:ℝ) ≤ t^8 at hHup
  change t^8/2 ≤ (H:ℝ) at hHlo
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD1
  have hlogD : log (D:ℝ) ≤ t := Real.log_le_log hD0 hDY
  have hlogD0 : 0 ≤ log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
  have hnatlog : (Nat.log 2 D:ℝ)+1 ≤ k*t := by
    have hn := Real.natLog_le_logb D 2
    rw [Real.logb] at hn
    have hd := div_le_div_of_nonneg_right hlogD hL.le
    calc
      _ ≤ t/log 2+1 := by linarith [hn.trans hd]
      _ ≤ t/log 2+t := by linarith
      _ = _ := by dsimp [k]; ring
  have hlogplus : 1+log (D:ℝ) ≤ 2*t := by linarith
  have hsum : (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0))
      ≤ t^24 := by
    calc
      _ ≤ (H:ℝ)^3 := squarefree_loss_bound H
      _ ≤ (t^8)^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHup _
      _ = _ := by ring
  have hsmall :
      (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) *
        (C*Y/t^30) ≤ C*Y/t^6 := by
    calc
      _ ≤ t^24*(C*Y/t^30) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by field_simp [ht0.ne'] <;> ring
  have hnum :
      (48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ)
      ≤ (102+2*B*k)*Y*t^2 := by
    calc
      _ ≤ (48*Y+B*Y*(k*t))*(2*t)+6*Y := by gcongr
      _ = 96*Y*t + 2*B*k*Y*t^2 + 6*Y := by ring
      _ ≤ 96*Y*t^2 + 2*B*k*Y*t^2 + 6*Y*t^2 := by
        have h1 : t ≤ t^2 := by nlinarith
        have h2 : (1:ℝ) ≤ t^2 := by nlinarith
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 96*Y)) le_rfl)
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6*Y))
      _ = _ := by ring
  have htail :
      ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
      ≤ (204+4*B*k)*Y/t^6 := by
    calc
      _ ≤ ((102+2*B*k)*Y*t^2)/(H:ℝ) := div_le_div_of_nonneg_right hnum hH0.le
      _ ≤ ((102+2*B*k)*Y*t^2)/(t^8/2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo
      _ = _ := by field_simp [ht0.ne'] <;> ring
  change _ ≤ (C+204+4*B*k)*Y/t^6
  calc
    _ ≤ C*Y/t^6 + (204+4*B*k)*Y/t^6 := add_le_add hsmall htail
    _ = _ := by ring
end TwinH2
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
theorem reciprocal_multiples_bound (s : Finset ℕ) {D q : ℕ} (hq : 0 < q)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) :
    (∑ d ∈ s, if q ∣ d then (d : ℝ)⁻¹ else 0) ≤ (1 + log (D : ℝ)) / q := by
  classical
  let I := Icc 1 D
  let T := I.image (q * ·)
  have hsub : s.filter (q ∣ ·) ⊆ T := by
    intro d hd
    obtain ⟨hds, m, rfl⟩ := mem_filter.mp hd
    have hm : 0 < m := by
      have hh := (hs (q*m) hds).1
      exact Nat.pos_of_ne_zero (by rintro rfl; simp at hh)
    have hmle : m ≤ q*m := by
      simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ q from hq)
    exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm, hmle.trans (hs _ hds).2⟩, rfl⟩
  have hharm : (∑ m ∈ I, (m : ℝ)⁻¹) ≤ 1 + log (D : ℝ) := by
    simpa only [I, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log D
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ d ∈ T, (d : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = ∑ m ∈ I, ((q*m : ℕ) : ℝ)⁻¹ :=
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hq he)
    _ = (∑ m ∈ I, (m : ℝ)⁻¹) / q := by
      simp only [Nat.cast_mul, mul_inv_rev, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := div_le_div_of_nonneg_right hharm (Nat.cast_nonneg q)
theorem reciprocal_totient_multiples_bound (s : Finset ℕ) {D q : ℕ} (hq : 0 < q)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) :
    (∑ d ∈ s, if q ∣ d then ((d.totient : ℝ)⁻¹) else 0) ≤
      ((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) / q := by
  let K : ℝ := (Nat.log 2 D : ℝ) + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ ∑ d ∈ s, K * (if q ∣ d then (d : ℝ)⁻¹ else 0) := by
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with hqd
      · have hpriv := le_log_mul_totient (hs d hd).1 (hs d hd).2
        have hden : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hs d hd).1
        have hd' : 0 < (d : ℝ) := by exact_mod_cast (hs d hd).1
        have hratio : (d : ℝ) ≤ K * d.totient := by dsimp [K]; exact_mod_cast hpriv
        rw [← div_eq_mul_inv, le_div_iff₀ hd', inv_mul_eq_div, div_le_iff₀ hden]
        exact hratio
      · simp
    _ = K * ∑ d ∈ s, (if q ∣ d then (d : ℝ)⁻¹ else 0) := (Finset.mul_sum ..).symm
    _ ≤ K * ((1 + log (D : ℝ)) / q) :=
      mul_le_mul_of_nonneg_left (reciprocal_multiples_bound s hq hs) hK
    _ = _ := by ring
theorem triple_coprime_loss (s : Finset ℕ) {D : ℕ}
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) (t : ℕ × ℕ × ℕ)
    (hp : t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime) :
    (∑ d ∈ s, if (tripleProduct t).Coprime d then 0 else ((d.totient : ℝ)⁻¹)) ≤
      ((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) *
        ((t.1 : ℝ)⁻¹ + (t.2.1 : ℝ)⁻¹ + (t.2.2 : ℝ)⁻¹) := by
  have h (d : ℕ) : (tripleProduct t).Coprime d ↔
      ¬ t.1 ∣ d ∧ ¬ t.2.1 ∣ d ∧ ¬ t.2.2 ∣ d := by
    simp only [tripleProduct, Nat.coprime_mul_iff_left, hp.1.coprime_iff_not_dvd,
      hp.2.1.coprime_iff_not_dvd, hp.2.2.coprime_iff_not_dvd, and_assoc]
  let f (q d : ℕ) : ℝ := if q ∣ d then (d.totient : ℝ)⁻¹ else 0
  calc
    _ ≤ ∑ d ∈ s, (f t.1 d + f t.2.1 d + f t.2.2 d) := by
      apply Finset.sum_le_sum
      intro d _
      have hd : 0 ≤ (d.totient : ℝ)⁻¹ := by positivity
      simp only [h, f]
      by_cases h₁ : t.1 ∣ d <;> by_cases h₂ : t.2.1 ∣ d <;> by_cases h₃ : t.2.2 ∣ d <;>
        simp [h₁, h₂, h₃]
    _ = (∑ d ∈ s, f t.1 d) + (∑ d ∈ s, f t.2.1 d) + (∑ d ∈ s, f t.2.2 d) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ _ := by
      have h₁ := reciprocal_totient_multiples_bound s hp.1.pos hs
      have h₂ := reciprocal_totient_multiples_bound s hp.2.1.pos hs
      have h₃ := reciprocal_totient_multiples_bound s hp.2.2.pos hs
      change _ + _ + _ ≤ _
      convert add_le_add (add_le_add h₁ h₂) h₃ using 1 <;> try rfl
      ring
noncomputable def maskedSieveWeight (P : ℕ) (w : ArithmeticFunction ℂ) (d : ℕ) : ℝ :=
  if d ∣ P then (w d).re else 0
noncomputable def residueBoxCount (Y a b c : ℝ) (d : ℕ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t => tripleProduct t % d = 2 % d)).card
noncomputable def coprimeBoxCount (Y a b c : ℝ) (d : ℕ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t => (tripleProduct t).Coprime d)).card
theorem signed_box_row (Y a b c : ℝ) (s : Finset ℕ) (P : ℕ) (w : ArithmeticFunction ℂ) :
    (∑ d ∈ s, (w d * primeBoxDiscrepancy Y a b c d) * (if d ∣ P then (1:ℂ) else 0)).re =
      ∑ d ∈ s, maskedSieveWeight P w d *
        (residueBoxCount Y a b c d - coprimeBoxCount Y a b c d / d.totient) := by
  classical
  have he (d : ℕ) : primeBoxDiscrepancy Y a b c d =
      ((residueBoxCount Y a b c d - coprimeBoxCount Y a b c d / d.totient : ℝ) : ℂ) := by
    simp [primeBoxDiscrepancy, residueBoxCount, coprimeBoxCount]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∣ P <;> simp [maskedSieveWeight, hd, he]
theorem box_coprime_loss (Y a b c U : ℝ) {D : ℕ} (s : Finset ℕ) (hD : 0 < D)
    (hs : ∀ d ∈ s, 0 < d ∧ d ≤ D) (hU : 0 < U)
    (ha : U ≤ Y^a) (hb : U ≤ Y^b) (hc : U ≤ Y^c) :
    (∑ d ∈ s, (((boxTriples Y a b c).card : ℝ) - coprimeBoxCount Y a b c d) / d.totient) ≤
      ((boxTriples Y a b c).card : ℝ) *
        (((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) * (3 / U)) := by
  classical
  let B := boxTriples Y a b c
  let K : ℝ := ((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ))
  have hlog : 0 ≤ log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hdiff (d : ℕ) : (B.card : ℝ) - coprimeBoxCount Y a b c d =
      ∑ t ∈ B, (if (tripleProduct t).Coprime d then (0 : ℝ) else 1) := by
    rw [sub_eq_iff_eq_add]
    change _ = _ + (((B.filter (fun t => (tripleProduct t).Coprime d)).card : ℕ) : ℝ)
    have hid : (((B.filter (fun t => (tripleProduct t).Coprime d)).card : ℕ) : ℝ) =
        ∑ t ∈ B, (if (tripleProduct t).Coprime d then (1:ℝ) else 0) :=
      (Finset.sum_boole _ _).symm
    rw [hid, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _t ∈ B, (1:ℝ) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        change (1 : ℝ) = (if (tripleProduct t).Coprime d then 0 else 1) +
          (if (tripleProduct t).Coprime d then 1 else 0)
        split_ifs <;> norm_num
  change (∑ d ∈ s, ((B.card : ℝ) - coprimeBoxCount Y a b c d) / d.totient) ≤
    (B.card : ℝ) * (K * (3 / U))
  calc
    _ = ∑ t ∈ B, ∑ d ∈ s,
      (if (tripleProduct t).Coprime d then 0 else (d.totient : ℝ)⁻¹) := by
        simp_rw [hdiff, div_eq_mul_inv, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro d _
        by_cases h : (tripleProduct t).Coprime d <;> simp [h]
    _ ≤ ∑ _t ∈ B, K * (3 / U) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨h1, h23⟩ := Finset.mem_product.mp ht
      obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
      have ht1 := (Finset.mem_filter.mp h1).2
      have ht2 := (Finset.mem_filter.mp h2).2
      have ht3 := (Finset.mem_filter.mp h3).2
      refine (triple_coprime_loss s hs t ⟨ht1.2, ht2.2, ht3.2⟩).trans ?_
      apply mul_le_mul_of_nonneg_left _ hK
      have e1 := one_div_le_one_div_of_le hU (ha.trans ht1.1.le)
      have e2 := one_div_le_one_div_of_le hU (hb.trans ht2.1.le)
      have e3 := one_div_le_one_div_of_le hU (hc.trans ht3.1.le)
      simp only [one_div] at e1 e2 e3
      rw [div_eq_mul_inv]
      linarith
    _ = _ := by simp [nsmul_eq_mul]
theorem total_box_row_le (Y a b c : ℝ) (s : Finset ℕ) (P : ℕ) (w : ArithmeticFunction ℂ)
    (hw : ∀ d, ‖w d‖ ≤ 1) :
    (∑ d ∈ s, maskedSieveWeight P w d *
      (residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient)) ≤
    ‖∑ d ∈ s, (w d * primeBoxDiscrepancy Y a b c d) * (if d ∣ P then (1:ℂ) else 0)‖ +
    ∑ d ∈ s, (((boxTriples Y a b c).card : ℝ) - coprimeBoxCount Y a b c d) / d.totient := by
  let M : ℝ := (boxTriples Y a b c).card
  let Z := ∑ d ∈ s, (w d * primeBoxDiscrepancy Y a b c d) * (if d ∣ P then (1:ℂ) else 0)
  calc
    _ = Z.re + ∑ d ∈ s, (-maskedSieveWeight P w d) *
        ((M - coprimeBoxCount Y a b c d) / d.totient) := by
      dsimp only [Z]
      rw [signed_box_row, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [M]
      ring
    _ ≤ _ := by
      apply add_le_add (Complex.re_le_norm Z)
      apply Finset.sum_le_sum
      intro d _
      have hmass : coprimeBoxCount Y a b c d ≤ M := by
        dsimp [coprimeBoxCount, M]
        exact_mod_cast Finset.card_filter_le (boxTriples Y a b c) (fun t => (tripleProduct t).Coprime d)
      have hden : 0 ≤ (M - coprimeBoxCount Y a b c d) / d.totient :=
        div_nonneg (sub_nonneg.mpr hmass) (Nat.cast_nonneg _)
      have hcoeff : -maskedSieveWeight P w d ≤ 1 := by
        by_cases hd : d ∣ P
        · simpa [maskedSieveWeight, hd] using
            (Complex.re_le_norm (-(w d))).trans (by simpa using hw d)
        · simp [maskedSieveWeight, hd]
      exact mul_le_of_le_one_left hden hcoeff
noncomputable def squareSieveRowError (D H : ℕ) (Y M E : ℝ) : ℝ :=
  (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) * E +
  ((48*Y+M*((Nat.log 2 D : ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩
noncomputable def oddSieveProduct (z : ℝ) : ℕ := ∏ p ∈ oddSievePrimes z, p
theorem odd_sieve_product_properties (z : ℝ) :
    Squarefree (oddSieveProduct z) ∧ (oddSieveProduct z).Coprime 2 ∧
      (oddSieveProduct z).primeFactors = oddSievePrimes z := by
  have hprime (p : ℕ) (hp : p ∈ oddSievePrimes z) := (mem_oddSievePrimes.mp hp).1
  constructor
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq => ?_)
      (fun p hp => (hprime p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime _ hp) (hprime _ hq)).mpr hpq)
  · constructor
    · apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      have hmeta := mem_oddSievePrimes.mp hp
      exact (Nat.coprime_primes hmeta.1 Nat.prime_two).mpr (ne_of_gt hmeta.2.1)
    · exact Nat.primeFactors_prod hprime
end TwinH2
end
section
open Filter Finset Real
open scoped Topology BigOperators
namespace TwinH2
theorem coprime_loss_log_saving {η θ ε : ℝ} (hη : 0 < η) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hε : 0 < ε) (A : ℕ) :
    ∀ᶠ Y : ℝ in atTop,
      let D := ⌊Y^θ⌋₊
      ((Nat.log 2 D : ℝ) + 1) * (1 + log (D:ℝ)) * (3 / Y^η) ≤ ε / (log Y)^A := by
  let K : ℝ := 1/log 2 + 1
  have hL2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hδ : 0 < ε/(6*K) := by positivity
  have hs := (isLittleO_log_rpow_rpow_atTop ((A+2:ℕ):ℝ) hη).bound hδ
  filter_upwards [hs, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with Y hsmall hlog hY1
  dsimp only
  let D := ⌊Y^θ⌋₊
  have hY0 := zero_lt_one.trans_le hY1
  have hYη := Real.rpow_pos_of_pos hY0 η
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hY1 hθ)
  have hDle : (D:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le θ)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hY1 hθ')
  have hlogD := Real.log_le_log (by exact_mod_cast hD1 : 0 < (D:ℝ)) hDle
  have hKbound : (Nat.log 2 D : ℝ) + 1 ≤ K * log Y := by
    have hn := Real.natLog_le_logb D 2
    rw [Real.logb] at hn
    have hd := div_le_div_of_nonneg_right hlogD hL2.le
    calc
      _ ≤ log Y / log 2 + 1 := by linarith [hn.trans hd]
      _ ≤ log Y / log 2 + log Y := by linarith
      _ = _ := by dsimp [K]; ring
  have h1 : 0 ≤ 1 + log (D:ℝ) := by positivity
  have hlog0 : 0 < log Y := zero_lt_one.trans_le hlog
  have hlog' : 1 + log (D:ℝ) ≤ 2 * log Y := by linarith
  have hs' : (log Y)^(A+2) ≤ ε/(6*K)*Y^η := by
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog0.le _),
      abs_of_nonneg hYη.le] using hsmall
  calc
    _ ≤ (K*log Y)*(2*log Y)*(3/Y^η) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hKbound hlog' h1 (mul_nonneg hK.le hlog0.le)) (by positivity)
    _ ≤ _ := by
      apply (le_div_iff₀ (pow_pos hlog0 A)).mpr
      calc
        _ = (6*K*(log Y)^(A+2))/Y^η := by rw [pow_add, pow_two]; ring
        _ ≤ ε := by
          apply (div_le_iff₀ hYη).mpr
          calc
            _ ≤ 6*K*(ε/(6*K)*Y^η) := mul_le_mul_of_nonneg_left hs' (by positivity)
            _ = _ := by field_simp
end TwinH2
end
section
open Real Filter Finset
open scoped Topology BigOperators
namespace TwinH2.Iwaniec
theorem box_row_error_log_six {η θ C : ℝ} (hη : 0 < η) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop,
      let D := ⌊Y^θ⌋₊
      let H := ⌊(log Y)^8⌋₊
      0 < H ∧ H ≤ D ∧ ∀ a b c : ℝ, a+b+c=1 →
        let M : ℝ := (boxTriples Y a b c).card
        squareSieveRowError D H Y M (C*Y/(log Y)^30) +
          M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η))
        ≤ (C+212+32*(1/log 2+1))*Y/(log Y)^6 := by
  have hc := coprime_loss_log_saving hη hθ.le hθ1 (by norm_num : (0:ℝ)<1) 6
  filter_upwards [hc, logarithmic_cutoff_le_level hθ,
    Real.tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with Y hcY hHD ht hY
  let D := ⌊Y^θ⌋₊
  let H := ⌊(log Y)^8⌋₊
  have hY0 : 0 < Y := by linarith
  have hD1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hY hθ.le)
  have hDY : (D:ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hY0.le θ)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hY hθ1)
  refine ⟨(logarithmic_cutoff_bounds ht).1,hHD,?_⟩
  intro a b c hsum
  let M : ℝ := (boxTriples Y a b c).card
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hMB : M ≤ 8*Y := boxTriples_card_le_eight hY0 hsum
  have hs := square_error_log_budget hY ht (by norm_num : (0:ℝ)≤8) hM hC hMB hD1 hDY
  have hs' : squareSieveRowError D H Y M (C*Y/(log Y)^30)
      ≤ (C+204+32*(1/log 2+1))*Y/(log Y)^6 := by
    simpa only [squareSieveRowError,show (4:ℝ)*8=32 by norm_num] using hs
  have ht0 : 0 < log Y := by linarith
  have hcp : M * (((Nat.log 2 D:ℝ)+1)*(1+log (D:ℝ))*(3/Y^η))
      ≤ 8*Y/(log Y)^6 := by
    calc
      _ ≤ M*(1/(log Y)^6) := mul_le_mul_of_nonneg_left hcY hM
      _ ≤ 8*Y*(1/(log Y)^6) := mul_le_mul_of_nonneg_right hMB (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (C+204+32*(1/log 2+1))*Y/(log Y)^6 + 8*Y/(log Y)^6 := add_le_add hs' hcp
    _ = _ := by ring
end TwinH2.Iwaniec
end

open Filter Finset Real TwinH2
open TwinH2.Iwaniec
open scoped Classical Topology BigOperators
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro C hC
  let θ : ℝ := 541/1000
  let η : ℝ := 1/20
  have ht : 0<θ := by norm_num [θ]
  have ht' : θ≤1 := by norm_num [θ]
  let A := C+212+32*(1/log 2+1)
  have hlog : 0<log (2:ℝ) := Real.log_pos (by norm_num)
  have hA : 0≤A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  have hbudget := box_row_error_log_six (show 0<η by norm_num [η]) ht ht' hC
  filter_upwards [hbudget,eventually_ge_atTop (4:ℝ)] with Y hb hY
  intro a b c angles
  dsimp only
  intro estimate w hw
  let Q := Y^θ
  let boxModuli (x : ℝ) := (Icc 1 ⌊x⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let D := ⌊Q⌋₊
  let H := ⌊(log Y)^8⌋₊
  let P := oddSieveProduct (sqrt Q)
  have hy : 1≤Y := by linarith
  have h0 : 0<Y := by linarith
  have ha : η≤a := by dsimp [η]; linarith [angles.1]
  have hbb : η≤b := by dsimp [η]; linarith [angles.2.2.1]
  have hc : η≤c := by dsimp [η]; linarith [angles.2.2.2.1]
  have hsum : a+b+c=1 := angles.2.2.2.2
  have hp : Squarefree P := (odd_sieve_product_properties _).1
  have hm (d : ℕ) (hd : d ∈ boxModuli Q) : 0<d ∧ d≤D :=
    mem_Icc.mp (mem_filter.mp hd).1
  have hmass := box_coprime_loss Y a b c (Y^η) (boxModuli Q)
    (hb.1.trans_le hb.2.1) hm (Real.rpow_pos_of_pos h0 η)
    (Real.rpow_le_rpow_of_exponent_le hy ha) (Real.rpow_le_rpow_of_exponent_le hy hbb)
    (Real.rpow_le_rpow_of_exponent_le hy hc)
  apply (le_trans (total_box_row_le Y a b c (boxModuli Q) P w hw.1.2) (add_le_add ?_ hmass)).trans (hb.2.2 a b c hsum)
  exact signed_sieve_error hp hb.1 hb.2.1 (by positivity) (by norm_num) (boxModuli Q)
    (fun d hd => (hm d hd).1.ne') (fun d hd => (hm d hd).2)
    w _ hw estimate (fun _ hd hd' => primeBoxDiscrepancy_majorant h0 hsum hd hd')
