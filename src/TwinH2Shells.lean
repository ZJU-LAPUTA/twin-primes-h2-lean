import OMAReductions.R_TwinPrimes_twin_primes_R2

/-!
# A local shell estimate sufficient for the original R2.H2

The shell input of `h2_of_ordered_shells` bounds disjoint shells with coefficient 49/200.
`signed_error_on_wu_boxes` transfers the signed estimate for a single choice of Wu's
box parameters to the exact squarefree sieve mask. The distribution estimate, signed
upper-bound sieve and passage from boxes to the shell input remain analytic inputs.
The formal target comes from Rahul Deora's OMA reduction #116737. The forward direction
of `site_iff_ordered` uses the sorted factor-list argument of @Oceanswave in OMA PR #175564.
-/

open Filter Finset Real
open scoped BigOperators

namespace TwinH2

/-- Pointwise twisting of a sieve weight by a completely multiplicative coefficient. -/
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

/-- Support and pointwise bound for a complex weight of order one. -/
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

/-- The twist preserves every factorization required in Wu's order-one distribution estimate. -/
theorem wellFactorable_twist {Q : ℝ} {weight : ArithmeticFunction ℂ} (h : WellFactorableOne Q weight)
    (χ : ℕ →* ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) : WellFactorableOne Q (twist χ weight) := by
  refine ⟨orderOne_twist h.1 χ hχ, ?_⟩
  intro A B hA hB hAB
  obtain ⟨f,g,hf,hg,he⟩ := h.2 A B hA hB hAB
  exact ⟨twist χ f, twist χ g, orderOne_twist hf χ hχ, orderOne_twist hg χ hχ,
    he ▸ twist_convolution χ f g⟩

/-- Indicator of positive integers supported on a specified set of primes, including all powers. -/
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

/-- The support twist alone does not enforce the extra squarefree condition in the sieve. -/
theorem sieve_mask {P d : ℕ} (hP : Squarefree P) :
    (if d ∣ P then (1 : ℂ) else 0) =
      primeSupportMask P.primeFactors d * (if Squarefree d then 1 else 0) := by
  classical
  change _ = (if d ≠ 0 ∧ d.primeFactors ⊆ P.primeFactors then (1 : ℂ) else 0) * _
  simp only [sieve_support_iff hP]
  by_cases hd : Squarefree d
  · simp [hd, hd.ne_zero]
  · simp [hd]

/-- A finite Fourier coefficient in the valuation variable, defined to vanish at zero. -/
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

/-- On the range below the period, the normalized character average selects one exact valuation. -/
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

/-- The valuation test is an exact finite average of unit scalar multiples of admissible twists. -/
theorem valuation_projection_twist {N q d k : ℕ} [NeZero N] (hd : d ≠ 0)
    (hv : d.factorization q < N) (hk : k < N) :
    (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * valuationTwist q j d) =
      if d.factorization q = k then 1 else 0 := by
  have he (j : ZMod N) : -(j * (k : ZMod N)) + j * (d.factorization q : ZMod N) =
      j * ((d.factorization q : ZMod N) - (k : ZMod N)) := by ring
  simpa only [valuationTwist, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hd,
    ← AddChar.map_add_eq_mul, he] using (valuation_projection hv hk)

/-- A single exact valuation restriction costs no loss in a uniform twisted discrepancy estimate. -/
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

/-- Uniform signed cancellation under all bounded completely multiplicative twists. -/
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

/-- Impose two or more copies of each specified prime. For a squarefree b, take its prime divisors. -/
noncomputable def restrictSquares (ps : List ℕ) (r : ℕ → ℂ) : ℕ → ℂ :=
  ps.foldr (fun q f d => f d * (if 2 ≤ d.factorization q then 1 else 0)) r

/-- The cost of imposing several valuation restrictions is independent of the Fourier period. -/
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

/-- For squarefree b, the signed cost of the actual sieve-modulus restriction b² ∣ d is 3^ω(b). -/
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

/-- Apply a signed distribution estimate to one square-divisibility term of the Möbius expansion. -/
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

/-- The exact finite Möbius expansion of the squarefree part of the Rosser sieve mask. -/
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

/-- Expand the signed sum over the actual sieve divisors, keeping each complex error inside its sum. -/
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

/-- Sum the trivial progression bound over all large square divisors, including multiples. -/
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

/-- Sum a restricted modulus row over its multiples without inserting extra multiplicity. -/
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

/-- Transfer uniform signed cancellation to the actual divisors of a squarefree sieve product. -/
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

/-- A polynomial loss in the logarithmic cutoff suffices for Wu's arbitrary log saving. -/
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

/-- The five odd primes used to upper-bound the twin-prime Euler product. -/
theorem euler_five_primes :
    (1-1/(3-1:ℝ)^2)*(1-1/(5-1:ℝ)^2)*(1-1/(7-1:ℝ)^2)*
      (1-1/(11-1:ℝ)^2)*(1-1/(13-1:ℝ)^2) = 11011/16384 := by norm_num

/-- The factor-list predicate appearing in the merged reduction. -/
def SitePredicate (p : ℕ) : Prop :=
  p.Prime ∧ (∀ q ∈ (p + 2).primeFactorsList, p < q ^ 10) ∧
  (p + 2).primeFactorsList.length = 3 ∧
  ((p + 2).primeFactorsList.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length = 1

/-- The middle and largest prime may coincide. -/
def OrderedShift (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
    a < b ∧ b ≤ c ∧ p + 2 = a * b * c ∧ p < a ^ 10 ∧ a ^ 5 ≤ p ^ 2 ∧ p ^ 2 < b ^ 5

theorem site_iff_ordered (p : ℕ) : SitePredicate p ↔ OrderedShift p := by
  constructor
  · rintro ⟨hp, hr, hlen, hfilter⟩
    refine ⟨hp, ?_⟩
    rcases hL : (p + 2).primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | tl⟩⟩⟩
    · simp [hL] at hlen
    · simp [hL] at hlen
    · simp [hL] at hlen
    · have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
      have hb : b.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
      have hc : c.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hL]; simp)
      have hsort : ([a,b,c] : List ℕ).SortedLE := hL ▸ Nat.primeFactorsList_sorted (p+2)
      have hab : a ≤ b := hsort (show (⟨0, by decide⟩ : Fin 3) ≤ ⟨1, by decide⟩ by decide)
      have hbc : b ≤ c := hsort (show (⟨1, by decide⟩ : Fin 3) ≤ ⟨2, by decide⟩ by decide)
      have hprod := Nat.prod_primeFactorsList (n := p+2) (by omega)
      rw [hL] at hprod hfilter
      have h1 : a ^ 5 ≤ p ^ 2 := by
        by_contra hn
        have hn' : ¬ b ^ 5 ≤ p ^ 2 := fun h => hn ((Nat.pow_le_pow_left hab 5).trans h)
        have hn'' : ¬ c ^ 5 ≤ p ^ 2 := fun h => hn' ((Nat.pow_le_pow_left hbc 5).trans h)
        simp [hn, hn', hn''] at hfilter
      have h2 : p ^ 2 < b ^ 5 := by
        by_contra! hn
        by_cases h3 : c ^ 5 ≤ p ^ 2 <;> simp [h1, hn, h3] at hfilter
      have hlt : a < b := by
        rcases hab.eq_or_lt with he | hl
        · rw [he] at h1
          omega
        · exact hl
      refine ⟨a,b,c,ha,hb,hc,hlt,hbc,?_,hr a (by rw [hL]; simp),h1,h2⟩
      simpa [mul_assoc] using hprod.symm
    · simp [hL] at hlen
  · rintro ⟨hp, a,b,c,ha,hb,hc,hab,hbc,hprod,hr,h1,h2⟩
    have perm : ([a,b,c] : List ℕ).Perm (p+2).primeFactorsList :=
      Nat.primeFactorsList_unique (by simpa [mul_assoc] using hprod.symm)
        (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl <;> assumption)
    have h3 : p ^ 2 < c ^ 5 := h2.trans_le (Nat.pow_le_pow_left hbc 5)
    refine ⟨hp, ?_, ?_, ?_⟩
    · intro q hq
      have hq' := perm.mem_iff.mpr hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl
      · exact hr
      · exact hr.trans_le (Nat.pow_le_pow_left hab.le 10)
      · exact hr.trans_le (Nat.pow_le_pow_left (hab.le.trans hbc) 10)
    · simpa using perm.length_eq.symm
    · have h := (perm.filter (fun q => decide (q ^ 5 ≤ p ^ 2))).length_eq
      simpa [h1, not_le.mpr h2, not_le.mpr h3] using h.symm

noncomputable def mass (X : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Icc 32 X).filter OrderedShift, log (p : ℝ) / (p : ℝ) * (1/2 : ℝ)

def boundary (n : ℕ) : ℕ := 2 ^ (2 ^ n : ℕ)

private theorem mass_mono : Monotone mass := by
  classical
  intro X Y hXY
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hXY⟩, hp.2⟩
  · intro p hp _
    have h32 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    exact mul_nonneg (div_nonneg (Real.log_nonneg h1) (by positivity)) (by norm_num)

private theorem boundary_mono : Monotone boundary := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.pow_le_pow_right (by decide : 0 < 2) h)

private theorem loglog_boundary (n : ℕ) :
    log (log (boundary n : ℝ)) = (n : ℝ)*log 2 + log (log 2) := by
  have h : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
  simp only [boundary, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [Real.log_mul (by positivity) h.ne']
  rw [Real.log_pow]

private theorem bracket {X : ℕ} (hx : 2 ≤ X) :
    ∃ n, boundary n ≤ X ∧ X < boundary (n+1) := by
  obtain ⟨k,hk,hxk⟩ := exists_nat_pow_near (show 1 ≤ X by omega) (by decide : 1 < (2:ℕ))
  have hk1 : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hxk
    omega
  obtain ⟨n,hn,hkn⟩ := exists_nat_pow_near hk1 (by decide : 1 < (2:ℕ))
  exact ⟨n, (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hk,
    hxk.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))⟩

/-- A bound on one shell. The difference is the half-weighted sum on `(E n, E (n+1)]`. -/
def OrderedShellEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, mass (boundary (n+1)) - mass (boundary n) ≤ (49/200 : ℝ)*log 2

/-- A rational constant sufficient for the shell estimate, using the four-panel certificate. -/
theorem four_panel_margin :
    (7/2 : ℝ) * (11011/16384) * (117679/1130976) < 49/200 := by norm_num

theorem h2_of_ordered_shells (hs : OrderedShellEstimate) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 := by
  classical
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hs
  let d : ℝ := (49/200 : ℝ)*log 2
  have hlog2 : 0 < log (2:ℝ) := Real.log_pos (by norm_num)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have accum (n : ℕ) (hn : N ≤ n) :
      mass (boundary n) ≤ mass (boundary N)+(n:ℝ)*d := by
    induction n, hn using Nat.le_induction with
    | base => simpa using (mul_nonneg (Nat.cast_nonneg N) hd)
    | succ k hk ih =>
      have hstep : mass (boundary (k+1))-mass (boundary k) ≤ d := hN k hk
      push_cast
      linarith
  let C := mass (boundary N)+(49/200 : ℝ)*(log 2-log (log 2))
  have divg : Tendsto (fun X : ℕ => log (log (X:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  unfold OMA.R_TwinPrimes_twin_primes_R2.H2
  filter_upwards [eventually_ge_atTop (boundary N), eventually_ge_atTop (2:ℕ),
    divg.eventually_ge_atTop (200*C)] with X hNX hx hC
  suffices hXm : mass X ≤ (1/4 : ℝ)*log (log (X:ℝ)) by
    dsimp only
    refine le_trans (le_of_eq ?_) hXm
    unfold mass
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => site_iff_ordered p
  obtain ⟨n,hlo,hhi⟩ := bracket hx
  have hNk : N ≤ n+1 := by
    by_contra! hn
    exact (not_le_of_gt hhi) ((boundary_mono hn.le).trans hNX)
  have hb2 : 2 ≤ boundary n := boundary_mono (Nat.zero_le n)
  have hb1 : 1 < (boundary n : ℝ) := by exact_mod_cast (by omega : 1 < boundary n)
  have hlog := Real.log_le_log (Real.log_pos hb1)
    (Real.log_le_log (by positivity : 0 < (boundary n:ℝ)) (by exact_mod_cast hlo : (boundary n:ℝ) ≤ (X:ℝ)))
  rw [loglog_boundary] at hlog
  have hsum := (mass_mono hhi.le).trans (accum (n+1) hNk)
  dsimp [d] at hsum
  dsimp [C] at hC
  push_cast at hsum
  linarith only [hsum, hlog, hC]

/-- The angular density after integrating out the larger prime in an ordered triple. -/
noncomputable def angularDensity (s : ℝ) : ℝ :=
  log ((3-5*s)/2) / (s*(1-s))

private noncomputable def major (s : ℝ) : ℝ :=
  5*(1-5*s)/(4*s*(3-5*s))

private noncomputable def primitive (s : ℝ) : ℝ :=
  (5/12 : ℝ)*log ((8/5 : ℝ)*(s*(3-5*s)^2))

private theorem log_le_symmetric {y : ℝ} (hy : 1 ≤ y) :
    log y ≤ (y-y⁻¹)/2 := by
  have hp : 0 < y := by linarith
  have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hy)
  simpa only [Real.sinh_eq, Real.exp_neg, Real.exp_log hp] using h

private theorem density_le {s : ℝ} (hs : s ∈ Set.Icc (1/10 : ℝ) (1/5)) :
    angularDensity s ≤ major s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have h1 : 0 < 1-s := by linarith [hs.2]
  have h3 : 0 < 3-5*s := by linarith [hs.2]
  have hy : 1 ≤ (3-5*s)/2 := by linarith [hs.2]
  unfold angularDensity major
  calc
    _ ≤ (((3-5*s)/2-((3-5*s)/2)⁻¹)/2)/(s*(1-s)) :=
      div_le_div_of_nonneg_right (log_le_symmetric hy) (mul_pos hs0 h1).le
    _ = _ := by
      field_simp [ne_of_gt hs0, ne_of_gt h1, ne_of_gt h3]
      ring

private theorem hasDerivAt_primitive {s : ℝ} (hs : s ∈ Set.Icc (1/10 : ℝ) (1/5)) :
    HasDerivAt primitive (major s) s := by
  have hs0 : 0 < s := by linarith [hs.1]
  have h3 : 0 < 3-5*s := by linarith [hs.2]
  have hlin := (hasDerivAt_const s (3:ℝ)).sub ((hasDerivAt_id s).const_mul (5:ℝ))
  have hp := (((hasDerivAt_id s).mul (hlin.pow 2)).const_mul (8/5 : ℝ))
  have hne : (8/5 : ℝ)*(s*(3-5*s)^2) ≠ 0 := by positivity
  have h := (hp.log hne).const_mul (5/12 : ℝ)
  convert h using 1 <;> try rfl
  change 5*(1-5*s)/(4*s*(3-5*s)) =
    (5/12)*((8/5)*(1*(3-5*s)^2+s*(2*(3-5*s)^(2-1:ℕ)*(0-5*1)))/((8/5)*(s*(3-5*s)^2)))
  field_simp [hs0.ne', h3.ne']
  ring

/-- An exact integral upper bound obtained from `log y ≤ (y - 1/y)/2`. -/
theorem angular_integral_bound :
    (∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s) ≤ 133/1280 := by
  have hab : (1/10:ℝ) ≤ 1/5 := by norm_num
  have hcont : ContinuousOn angularDensity (Set.uIcc (1/10:ℝ) (1/5)) := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : 0 < 1-s := by linarith [hs.2]
    have h3 : 0 < 3-5*s := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold angularDensity
    fun_prop (disch := positivity)
  have hmcont : ContinuousOn major (Set.uIcc (1/10:ℝ) (1/5)) := by
    rw [Set.uIcc_of_le hab]
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h3 : 0 < 3-5*s := by linarith [hs.2]
    apply ContinuousAt.continuousWithinAt
    unfold major
    fun_prop (disch := positivity)
  have hd : ∀ s ∈ Set.uIcc (1/10:ℝ) (1/5), HasDerivAt primitive (major s) s := by
    rw [Set.uIcc_of_le hab]
    exact fun s hs => hasDerivAt_primitive hs
  have hmaj := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hmcont.intervalIntegrable
  have hl := log_le_symmetric (y := (32/25:ℝ)) (by norm_num)
  calc
    _ ≤ ∫ s in (1/10:ℝ)..(1/5:ℝ), major s :=
      intervalIntegral.integral_mono_on hab hcont.intervalIntegrable hmcont.intervalIntegrable
        (fun _ hs => density_le hs)
    _ = primitive (1/5) - primitive (1/10) := hmaj
    _ = (5/12 : ℝ)*log (32/25 : ℝ) := by norm_num [primitive]
    _ ≤ 133/1280 := by norm_num at hl ⊢; linarith

/-- Remaining analytic input for the fixed 4/7 route, with its finite Euler-product upper bound. -/
def WuShellAsymptotic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    mass (boundary (n+1)) - mass (boundary n) ≤
      ((7/2:ℝ)*(11011/16384)*(∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s)+ε)*log 2

theorem ordered_shells_of_wu (hw : WuShellAsymptotic) : OrderedShellEstimate := by
  have hI := angular_integral_bound
  have hd := hw (1/2000) (by norm_num)
  filter_upwards [hd] with n hn
  exact hn.trans (mul_le_mul_of_nonneg_right (by linarith only [hI]) (Real.log_nonneg (by norm_num)))

theorem h2_of_wu (hw : WuShellAsymptotic) : OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_ordered_shells (ordered_shells_of_wu hw)

/-- The odd-prime Euler product, extended by factors equal to one on the other naturals. -/
noncomputable def twinEulerConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1

/-- Monotone convergence of finite products makes the five-prime certificate an upper bound. -/
theorem twinEulerConstant_upper : twinEulerConstant ≤ 11011/16384 := by
  let f (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
  let F (s : Finset ℕ) := ∏ p ∈ s, f p
  have hf (p : ℕ) : 0 ≤ f p ∧ f p ≤ 1 := by
    dsimp only [f]
    split_ifs with hp
    · have hp' : (2:ℝ) < p := by exact_mod_cast hp.2
      have hden : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      have hpos := zero_lt_one.trans_le hden
      exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr hden), sub_le_self _ (by positivity)⟩
    · norm_num
  have hmono : Antitone F := fun _ _ h => Finset.prod_le_prod_of_subset_of_le_one h
    (fun p _ => (hf p).1) (fun p _ _ => (hf p).2)
  have hbd : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact Finset.prod_nonneg (fun p _ => (hf p).1)
  have hprod : HasProd f (⨅ s, F s) := tendsto_atTop_ciInf hmono hbd
  change (∏' p, f p) ≤ _
  rw [hprod.tprod_eq]
  refine (ciInf_le hbd ({3,5,7,11,13} : Finset ℕ)).trans ?_
  norm_num [F, f, Finset.prod_insert]

/-- Convert the shell estimate with the twin-prime Euler product to the five-prime bound. -/
theorem wu_shells_of_euler (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    mass (boundary (n+1)) - mass (boundary n) ≤
      ((7/2:ℝ)*twinEulerConstant*(∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s)+ε)*log 2) :
    WuShellAsymptotic := by
  have hI : 0 ≤ ∫ s in (1/10:ℝ)..(1/5:ℝ), angularDensity s := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro s hs
    have hs0 : 0 < s := by linarith [hs.1]
    have h1 : 0 < 1 - s := by linarith [hs.2]
    exact div_nonneg (Real.log_nonneg (by linarith [hs.2])) (mul_nonneg hs0.le h1.le)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  have hcoef : (7/2:ℝ)*twinEulerConstant ≤ (7/2:ℝ)*(11011/16384) :=
    mul_le_mul_of_nonneg_left twinEulerConstant_upper (by norm_num)
  exact hn.trans (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right hcoef hI) (le_refl ε))
    (Real.log_nonneg (by norm_num)))

noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)

noncomputable def boxModuli (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime 2)

noncomputable def boxTriples (Y a b c : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (boxPrimes (Y^a)).product ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))

def tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2

/-- Wu's triple-prime discrepancy at residue 2, with the coprime main term and ordered tuples. -/
noncomputable def primeBoxDiscrepancy (Y a b c : ℝ) (d : ℕ) : ℂ := by
  classical
  let triples := boxTriples Y a b c
  exact ((triples.filter (fun t => tripleProduct t % d = 2 % d)).card : ℂ) -
    ((triples.filter (fun t => (tripleProduct t).Coprime d)).card : ℂ)/(d.totient : ℂ)

/-- One instance of the distribution estimate, uniform in the prime boxes and the weights. -/
def WuBoxBound (η ρ A : ℝ) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      η ≤ a → η ≤ b → η ≤ c → a+b+c = 1 →
      let Q := Y^((4/7:ℝ)-ρ)
      ∀ f : ArithmeticFunction ℂ, WellFactorableOne Q f →
        ‖∑ d ∈ boxModuli Q, f d * primeBoxDiscrepancy Y a b c d‖ ≤ C*Y/(log Y)^A

/-- The family of triple-prime estimates stated by Wu's Lemma 2.9. -/
def WuBoxDistribution : Prop :=
  ∀ η ρ A : ℝ, 0 < η → 0 < ρ → ρ < 4/7 → 0 < A → WuBoxBound η ρ A

/-- Specialize the exact valuation transfer to Wu's actual ordered prime boxes and odd moduli. -/
theorem square_error_on_wu_boxes (hw : WuBoxDistribution) (η ρ A : ℝ)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ' : ρ < 4/7) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      η ≤ a → η ≤ b → η ≤ c → a+b+c = 1 →
      let Q := Y^((4/7:ℝ)-ρ)
      ∀ (S : Finset ℕ) (weight : ArithmeticFunction ℂ), WellFactorableOne Q weight →
        ∀ k : ℕ, Squarefree k →
          ‖∑ d ∈ boxModuli Q, ((weight d * primeSupportMask S d) * primeBoxDiscrepancy Y a b c d) *
            (if k^2 ∣ d then 1 else 0)‖ ≤ (3:ℝ)^k.primeFactors.card * (C*Y/(log Y)^A) := by
  obtain ⟨C,hC,he⟩ := hw η ρ A hη hρ hρ' hA
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with Y hY
  intro a b c ha hb hc hsum
  dsimp only
  intro S weight hwgt k hk
  apply restricted_wu_error S weight _ hwgt (hY a b c ha hb hc hsum) hk
  intro d hd
  exact Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1

private def tripleList (t : ℕ × ℕ × ℕ) : List ℕ := [t.1,t.2.1,t.2.2]

private theorem tripleList_injective : Function.Injective tripleList := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  simpa [tripleList] using h

/-- A fixed integer has at most six ordered prime-triple representations, also on the diagonal. -/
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

/-- Bound one residue class by recording the quotient and the six possible factor orders. -/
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

/-- Pointwise trivial bound for the exact box discrepancy, with the coprime main term included. -/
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

/-- The large-square calculation uses the sixfold multiplicity and the product cutoff 8Y. -/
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

/-- An elementary uniform substitute for an asymptotic upper bound on d / phi(d). -/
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

/-- Uniform pointwise majorant needed by the large-square tail for the actual Wu boxes. -/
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

/-- The full finite squarefree transfer on prime boxes, conditional only on the stated Wu distribution. -/
theorem signed_error_on_wu_boxes (η ρ A : ℝ) (hw : WuBoxBound η ρ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      η ≤ a → η ≤ b → η ≤ c → a+b+c = 1 →
      let Q := Y^((4/7:ℝ)-ρ)
      let D := ⌊Q⌋₊
      let M : ℝ := (boxTriples Y a b c).card
      ∀ (P H : ℕ) (weight : ArithmeticFunction ℂ), Squarefree P → 0 < H → H ≤ D →
        WellFactorableOne Q weight →
        ‖∑ d ∈ boxModuli Q, (weight d * primeBoxDiscrepancy Y a b c d) *
          (if d ∣ P then (1:ℂ) else 0)‖ ≤
        (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0))*(C*Y/(log Y)^A) +
        ((48*Y+M*((Nat.log 2 D:ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ) := by
  obtain ⟨C,hC,he⟩ := hw
  refine ⟨C,hC,?_⟩
  filter_upwards [he, eventually_gt_atTop (0:ℝ)] with Y hY hYpos
  intro a b c ha hb hc hsum
  dsimp only
  intro P H weight hP hH hHD hweight
  refine signed_sieve_error hP hH hHD (by positivity) (by norm_num) _ ?_ ?_
    weight _ hweight (hY a b c ha hb hc hsum) (fun d hd hD => primeBoxDiscrepancy_majorant hYpos hsum hd hD)
  · intro d hd
    exact Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
  · intro d hd
    exact (mem_Icc.mp (mem_filter.mp hd).1).2

end TwinH2
