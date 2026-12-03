import TwinH2Shells

open Filter Finset Real
open scoped BigOperators

namespace TwinH2

/-- The harmonic sum over moduli containing one prescribed prime factor. -/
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

/-- The sum of local densities over the missing coprime classes caused by one prime. -/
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

/-- Reciprocal-totient cost of replacing coprime box mass by total mass, for one tuple. -/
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

/-- Real part of a modulus coefficient after the exact squarefree sieve restriction. -/
noncomputable def maskedSieveWeight (P : ℕ) (w : ArithmeticFunction ℂ) (d : ℕ) : ℝ :=
  if d ∣ P then (w d).re else 0

/-- Count of a residue class with the original ordered box multiplicities. -/
noncomputable def residueBoxCount (Y a b c : ℝ) (d : ℕ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t => tripleProduct t % d = 2 % d)).card

/-- Count of tuples whose product is coprime to the modulus. -/
noncomputable def coprimeBoxCount (Y a b c : ℝ) (d : ℕ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t => (tripleProduct t).Coprime d)).card

/-- The real row cut from Wu's complex signed discrepancy; no absolute value is taken per modulus. -/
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

/-- Uniform elementary loss from the noncoprime tuples in a genuine dyadic box. -/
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

/-- Exit from a total-mass sieve row to the modulus average covered by Wu's theorem. -/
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

/-- Exact count sifted by the prescribed product of odd primes. -/
noncomputable def siftedBoxCount (Y a b c : ℝ) (P : ℕ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t => (tripleProduct t - 2).Coprime P)).card

/-- Exact ordered box count of prime shifts at or above the sieve cutoff. -/
noncomputable def primeShiftBoxCount (Y a b c z : ℝ) : ℝ :=
  ((boxTriples Y a b c).filter (fun t =>
    (tripleProduct t - 2).Prime ∧ z ≤ ((tripleProduct t - 2 : ℕ) : ℝ))).card

theorem prime_shift_box_le_sifted (Y a b c z : ℝ) {P : ℕ} (hP : P ≠ 0)
    (hz : ∀ q ∈ P.primeFactors, (q : ℝ) < z) :
    primeShiftBoxCount Y a b c z ≤ siftedBoxCount Y a b c P := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hB, hp, hz'⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨hB, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdiv
  exact (not_lt_of_ge hz') (hz _ (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hP⟩))

/-- Signed row in the *total* density convention of the linear sieve. -/
noncomputable def totalBoxRow (Y a b c Q : ℝ) (P : ℕ) (w : ArithmeticFunction ℂ) : ℝ :=
  ∑ d ∈ boxModuli Q, maskedSieveWeight P w d *
    (residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient)

/-- Explicit one-row loss from the old squarefree transfer, shared by all sieve weights. -/
noncomputable def squareSieveRowError (D H : ℕ) (Y M E : ℝ) : ℝ :=
  (∑ k ∈ Icc 1 H, (if Squarefree k then (3:ℝ)^k.primeFactors.card else 0)) * E +
  ((48*Y+M*((Nat.log 2 D : ℝ)+1))*(1+log (D:ℝ))+6*(D:ℝ))/(H:ℝ)

/-- Wu's signed distribution and the signed linear-sieve inequality give an explicit prime
box bound. The main coefficient and the number of well-factorable rows are preserved. -/
theorem prime_box_upper_of_wu (η ρ A : ℝ) (hw : WuBoxBound η ρ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      η ≤ a → η ≤ b → η ≤ c → a+b+c = 1 →
      let Q := Y^((4/7:ℝ)-ρ)
      let D := ⌊Q⌋₊
      let M : ℝ := (boxTriples Y a b c).card
      ∀ (P H L : ℕ) (z main : ℝ) (weights : Fin L → ArithmeticFunction ℂ),
        Squarefree P → (∀ p ∈ P.primeFactors, (p:ℝ) < z) → 0 < H → H ≤ D →
        (∀ l, WellFactorableOne Q (weights l)) →
        siftedBoxCount Y a b c P ≤ M * main + ∑ l, totalBoxRow Y a b c Q P (weights l) →
        primeShiftBoxCount Y a b c z ≤ M * main + (L:ℝ) *
          (squareSieveRowError D H Y M (C*Y/(log Y)^A) +
           M * (((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) * (3 / Y^η))) := by
  obtain ⟨C,hC,hE⟩ := signed_error_on_wu_boxes η ρ A hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hE, eventually_ge_atTop (1:ℝ)] with Y hY hY1
  intro a b c ha hb hc hsum
  dsimp only
  intro P H L z main weights hP hz hH hHD hweights hupper
  let Q := Y^((4/7:ℝ)-ρ)
  let D := ⌊Q⌋₊
  let M : ℝ := (boxTriples Y a b c).card
  let U := Y^η
  let E := squareSieveRowError D H Y M (C*Y/(log Y)^A)
  let R := M * (((Nat.log 2 D : ℝ) + 1) * (1 + log (D : ℝ)) * (3 / U))
  have hs (d : ℕ) (hd : d ∈ boxModuli Q) : 0 < d ∧ d ≤ D :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hcop := box_coprime_loss Y a b c U (boxModuli Q) (hH.trans_le hHD) hs
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le hY1) η)
    (Real.rpow_le_rpow_of_exponent_le hY1 ha)
    (Real.rpow_le_rpow_of_exponent_le hY1 hb)
    (Real.rpow_le_rpow_of_exponent_le hY1 hc)
  have hrow (l : Fin L) : totalBoxRow Y a b c Q P (weights l) ≤ E + R := by
    refine (total_box_row_le Y a b c (boxModuli Q) P (weights l) (hweights l).1.2).trans ?_
    exact add_le_add (hY a b c ha hb hc hsum P H (weights l) hP hH hHD (hweights l)) hcop
  refine ((prime_shift_box_le_sifted Y a b c z hP.ne_zero hz).trans hupper).trans ?_
  apply add_le_add le_rfl
  refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ => hrow l)).trans ?_
  simp [nsmul_eq_mul, mul_add, E, R, Q, D, M, U]


/-- Pointwise finite upper-sieve test. Its inputs are divisors of the presieving product;
the sequence to which the sieve will later be applied does not occur in this test. -/
def UpperOnSieveDivisors (Q : ℝ) (P : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P → (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ boxModuli Q, if d ∣ n then v d else 0

private theorem two_le_box_product (Y a b c : ℝ) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boxTriples Y a b c) : 2 ≤ tripleProduct t := by
  obtain ⟨h1,h23⟩ := Finset.mem_product.mp ht
  obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
  have hu := (Finset.mem_filter.mp h1).2.2.two_le
  have hv := (Finset.mem_filter.mp h2).2.2.two_le
  have hw := (Finset.mem_filter.mp h3).2.2.two_le
  exact (by decide : 2 ≤ 2*2*2).trans (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw)

/-- A finite upper weight bounds the actual mass of sifted ordered triples. -/
theorem sifted_box_le_weighted_residues (Y a b c Q : ℝ) (P : ℕ) (v : ℕ → ℝ)
    (hupper : UpperOnSieveDivisors Q P v) :
    siftedBoxCount Y a b c P ≤ ∑ d ∈ boxModuli Q,
      (if d ∣ P then v d else 0) * residueBoxCount Y a b c d := by
  classical
  let B := boxTriples Y a b c
  let n (t : ℕ × ℕ × ℕ) := Nat.gcd (tripleProduct t - 2) P
  calc
    _ = ∑ t ∈ B, (if n t = 1 then (1:ℝ) else 0) := by
      simp [siftedBoxCount, B, n, Nat.Coprime]
    _ ≤ ∑ t ∈ B, ∑ d ∈ boxModuli Q, (if d ∣ n t then v d else 0) :=
      Finset.sum_le_sum fun t _ => hupper (n t) (Nat.gcd_dvd_right _ _)
    _ = ∑ d ∈ boxModuli Q, ∑ t ∈ B, (if d ∣ n t then v d else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ∣ P
      · have ht (t : ℕ × ℕ × ℕ) (hB : t ∈ B) :
            d ∣ n t ↔ tripleProduct t % d = 2 % d := by
          have hm := two_le_box_product Y a b c hB
          have hmod : (2 % d = tripleProduct t % d) ↔ d ∣ tripleProduct t - 2 :=
            Nat.modEq_iff_dvd' hm
          simpa only [n, Nat.dvd_gcd_iff, hd, and_true, eq_comm] using hmod.symm
        simp only [if_pos hd]
        calc
          _ = ∑ t ∈ B, if tripleProduct t % d = 2 % d then v d else 0 := by
            apply Finset.sum_congr rfl
            intro t hB
            simp only [ht t hB]
          _ = _ := by rw [← Finset.sum_filter]; simp [residueBoxCount, B, nsmul_eq_mul, mul_comm]
      · simp [n, Nat.dvd_gcd_iff, hd]

/-- Main polynomial associated to one signed modulus row. -/
noncomputable def sieveMainRow (Q : ℝ) (P : ℕ) (w : ArithmeticFunction ℂ) : ℝ :=
  ∑ d ∈ boxModuli Q, maskedSieveWeight P w d / d.totient

/-- Divisor majorization supplies the signed sieve inequality used by the Wu-box theorem. -/
theorem signed_sieve_of_upper_divisors (Y a b c Q : ℝ) (P L : ℕ) (weights : Fin L → ArithmeticFunction ℂ)
    (hupper : UpperOnSieveDivisors Q P (fun d => ∑ l, (weights l d).re)) :
    siftedBoxCount Y a b c P ≤ ((boxTriples Y a b c).card : ℝ) * (∑ l, sieveMainRow Q P (weights l)) +
      ∑ l, totalBoxRow Y a b c Q P (weights l) := by
  refine (sifted_box_le_weighted_residues Y a b c Q P _ hupper).trans_eq ?_
  simp only [sieveMainRow, totalBoxRow, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L)))]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∣ P
  · simp only [maskedSieveWeight, if_pos hd, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp [maskedSieveWeight, hd]

private theorem orderOne_mono {A B : ℝ} {f : ArithmeticFunction ℂ}
    (hf : OrderOneAt A f) (hAB : A ≤ B) : OrderOneAt B f :=
  ⟨fun n hn => hf.1 n (hAB.trans_lt hn), hf.2⟩

private theorem orderOne_unit {Q : ℝ} (hQ : 1 ≤ Q) : OrderOneAt Q (1 : ArithmeticFunction ℂ) := by
  constructor
  · intro n hn
    have h : n ≠ 1 := by rintro rfl; norm_num at hn; linarith
    simp [h]
  · intro n
    by_cases h : n = 1 <;> simp [h]

/-- Every bounded coefficient sequence supported up to R already has order-one
factorizations at Q whenever R² ≤ Q. The two factors may depend on the split. -/
theorem wellFactorable_of_square_support {R Q : ℝ} (hR : 1 ≤ R) (hRQ : R*R ≤ Q)
    (w : ArithmeticFunction ℂ) (hw : OrderOneAt R w) : WellFactorableOne Q w := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hRQ' : R ≤ Q := (by simpa using mul_le_mul_of_nonneg_left hR hR0.le : R ≤ R*R).trans hRQ
  refine ⟨orderOne_mono hw hRQ', ?_⟩
  intro A B hA hB he
  by_cases hRA : R ≤ A
  · exact ⟨w, 1, orderOne_mono hw hRA, orderOne_unit hB, (mul_one w).symm⟩
  · have hRB : R ≤ B := by
      by_contra! hBR
      have hmul := (mul_lt_mul_of_pos_right (lt_of_not_ge hRA) (zero_lt_one.trans_le hB)).trans
        (mul_lt_mul_of_pos_left hBR hR0)
      linarith
    exact ⟨1, w, orderOne_unit hA, orderOne_mono hw hRB, (one_mul w).symm⟩

/-- The exact inclusion-exclusion weight on all divisors of a given positive primorial. -/
noncomputable def exactSieveWeight (P : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun d => if d ∣ P then (ArithmeticFunction.moebius d : ℂ) else 0, by simp⟩

theorem exact_weight_wellFactorable {P : ℕ} (hP : 0 < P) {Q : ℝ} (hQ : (P:ℝ)*(P:ℝ) ≤ Q) :
    WellFactorableOne Q (exactSieveWeight P) := by
  apply wellFactorable_of_square_support (by exact_mod_cast hP) hQ
  constructor
  · intro n hn
    have h : ¬ n ∣ P := by
      intro hdiv
      exact (not_le_of_gt hn) (by exact_mod_cast Nat.le_of_dvd hP hdiv)
    simp [exactSieveWeight, h]
  · intro n
    change ‖(if n ∣ P then (ArithmeticFunction.moebius n : ℂ) else 0)‖ ≤ 1
    rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;>
      by_cases hd : n ∣ P <;> simp [hd,h]

private theorem boxModuli_filter_dvd {n : ℕ} {Q : ℝ} (hn : 0 < n) (hnQ : (n:ℝ) ≤ Q)
    (hodd : n.Coprime 2) : (boxModuli Q).filter (· ∣ n) = n.divisors := by
  ext d
  constructor
  · intro hd
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn.ne'⟩
  · intro hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hle : (d:ℝ) ≤ Q := (by exact_mod_cast Nat.le_of_dvd hn hdvd : (d:ℝ) ≤ n).trans hnQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor hle⟩, Nat.Coprime.coprime_dvd_left hdvd hodd⟩, hdvd⟩

/-- The inclusion-exclusion coefficient attains the pointwise sieve test with equality,
for all divisors of every odd P up to the modulus cutoff. -/
theorem exact_weight_divisor_identity {P n : ℕ} {Q : ℝ} (hP : 0 < P) (hodd : P.Coprime 2)
    (hQ : (P : ℝ) ≤ Q) (hn : n ∣ P) :
    (∑ d ∈ boxModuli Q, if d ∣ n then (exactSieveWeight P d).re else 0) =
      if n = 1 then 1 else 0 := by
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn hP
  have hnQ := (by exact_mod_cast Nat.le_of_dvd hP hn : (n:ℝ) ≤ P).trans hQ
  rw [← Finset.sum_filter, boxModuli_filter_dvd hn0 hnQ (Nat.Coprime.coprime_dvd_left hn hodd)]
  calc
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [exactSieveWeight, ((Nat.mem_divisors.mp hd).1.trans hn)]
    _ = ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
    _ = _ := by
      rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
        ArithmeticFunction.one_apply]
      split_ifs <;> norm_num

/-- An explicit family satisfying the finite test independently of any distribution theorem. -/
theorem exact_weight_upper {P : ℕ} {Q : ℝ} (hP : 0 < P) (hodd : P.Coprime 2)
    (hQ : (P:ℝ) ≤ Q) :
    UpperOnSieveDivisors Q P (fun d => (exactSieveWeight P d).re) :=
  fun _ hn => (exact_weight_divisor_identity hP hodd hQ hn).symm.le

/-- Main term evaluated over the actual sieve divisors, valid even when Q is nonintegral. -/
theorem exact_weight_main {P : ℕ} {Q : ℝ} (hP : 0 < P) (hodd : P.Coprime 2) (hQ : (P:ℝ) ≤ Q) :
    sieveMainRow Q P (exactSieveWeight P) =
      ∑ d ∈ P.divisors, (ArithmeticFunction.moebius d : ℝ) / d.totient := by
  unfold sieveMainRow
  calc
    _ = ∑ d ∈ boxModuli Q, if d ∣ P then (ArithmeticFunction.moebius d : ℝ) / d.totient else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ∣ P <;> simp [maskedSieveWeight, exactSieveWeight, hd]
    _ = _ := by rw [← Finset.sum_filter, boxModuli_filter_dvd hP hQ hodd]

/-- The signed local density whose sum occurs in exact inclusion-exclusion. -/
noncomputable def moebiusOverTotient : ArithmeticFunction ℝ :=
  ⟨fun d => (ArithmeticFunction.moebius d : ℝ) / (d.totient : ℝ), by simp⟩

theorem moebiusOverTotient_multiplicative : moebiusOverTotient.IsMultiplicative := by
  constructor
  · simp [moebiusOverTotient]
  · intro m n hmn
    change (ArithmeticFunction.moebius (m*n) : ℝ) / (Nat.totient (m*n) : ℝ) =
      ((ArithmeticFunction.moebius m : ℝ) / m.totient) * ((ArithmeticFunction.moebius n : ℝ) / n.totient)
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
    push_cast
    ring

/-- For exact weights the signed main polynomial is the genuine one-dimensional Euler product. -/
theorem exact_weight_euler {P : ℕ} {Q : ℝ} (hP : Squarefree P) (hodd : P.Coprime 2) (hQ : (P:ℝ) ≤ Q) :
    sieveMainRow Q P (exactSieveWeight P) =
      ∏ p ∈ P.primeFactors, (1 - 1 / ((p:ℝ) - 1)) := by
  rw [exact_weight_main (Nat.pos_of_ne_zero hP.ne_zero) hodd hQ]
  change (∑ d ∈ P.divisors, moebiusOverTotient d) = _
  rw [← moebiusOverTotient_multiplicative.prodPrimeFactors_one_add_of_squarefree hP]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := (Nat.mem_primeFactors.mp hp).1
  change 1 + (ArithmeticFunction.moebius p : ℝ) / (p.totient : ℝ) = _
  rw [ArithmeticFunction.moebius_apply_prime hprime, Nat.totient_prime hprime, Nat.cast_sub hprime.one_le]
  push_cast
  ring


/-- With the two odd primes 3 and 5 the four signed terms give main coefficient 3/8. -/
theorem exact_weight_fifteen_main {Q : ℝ} (hQ : 15 ≤ Q) :
    sieveMainRow Q 15 (exactSieveWeight 15) = 3/8 := by
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have hsf : Squarefree (15 : ℕ) :=
    (Nat.squarefree_mul (by decide : (3:ℕ).Coprime 5)).mpr ⟨h3.squarefree,h5.squarefree⟩
  rw [exact_weight_euler hsf (by decide) (by simpa using hQ)]
  have hds : Nat.primeFactors 15 = {3,5} := by
    calc
      _ = (∏ p ∈ ({3,5}:Finset ℕ), p).primeFactors := by norm_num [Finset.prod_insert]
      _ = _ := Nat.primeFactors_prod (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> assumption)
  rw [hds]
  norm_num [Finset.prod_insert]

/-- These exact rational inequalities reserve the permitted error at the 73/128 level. -/
theorem fixed_linear_sieve_constants :
    (2 / (73/128 : ℝ)) * (11011/16384) * (133/1280) = 1464463/5980160 ∧
    (1464463/5980160 : ℝ) + 1/10000 < 49/200 ∧ (49/200 : ℝ) < 1/4 := by
  norm_num


/-- A level-supported function has the same divisor sum on the odd Wu moduli and on
the full divisor set, even when P itself exceeds Q. -/
theorem supported_divisor_sum {Q : ℝ} {n : ℕ} {v : ℕ → ℝ} (hn0 : 0 < n)
    (hodd : n.Coprime 2) (hsupp : ∀ d : ℕ, d ∣ n → Q < (d:ℝ) → v d = 0) :
    (∑ d ∈ n.divisors, v d) = ∑ d ∈ boxModuli Q, if d ∣ n then v d else 0 := by
  classical
  let u : Finset ℕ := n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Q)
  have he : u = (boxModuli Q).filter (· ∣ n) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdivs,hQ⟩ := Finset.mem_filter.mp hd
      have hdvd := (Nat.mem_divisors.mp hdivs).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdivs, Nat.le_floor hQ⟩,
          Nat.Coprime.coprime_dvd_left hdvd hodd⟩, hdvd⟩
    · intro hd
      obtain ⟨hbox,hdiv⟩ := Finset.mem_filter.mp hd
      have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hbox).1
      have hQ : 0 ≤ Q := by
        by_contra! hnQ
        rw [Nat.floor_of_nonpos hnQ.le] at hd'
        omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn0.ne'⟩,
        (by exact_mod_cast hd'.2 : (d:ℝ) ≤ (⌊Q⌋₊ : ℕ)).trans (Nat.floor_le hQ)⟩
  calc
    _ = ∑ d ∈ u, v d := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hu'
      have hnq : Q < (d:ℝ) := by
        by_contra! hle
        exact hu' (Finset.mem_filter.mpr ⟨hd,hle⟩)
      exact hsupp d (Nat.mem_divisors.mp hd).1 hnq
    _ = _ := by rw [he, Finset.sum_filter]

/-- A standard upper Moebius coefficient (for instance a Rosser coefficient) supplies
the finite divisor test after restriction to an odd sieve product and its level. -/
theorem upper_on_sieve_of_upperMoebius {Q : ℝ} {P : ℕ} {v : ℕ → ℝ} (hP : 0 < P)
    (hodd : P.Coprime 2) (hu : BoundingSieve.IsUpperMoebius v)
    (hsupp : ∀ d : ℕ, d ∣ P → Q < (d:ℝ) → v d = 0) : UpperOnSieveDivisors Q P v := by
  intro n hn
  apply (hu n).trans
  apply le_of_eq
  exact supported_divisor_sum (Nat.pos_of_dvd_of_pos hn hP) (Nat.Coprime.coprime_dvd_left hn hodd)
    (fun d hd hq => hsupp d (hd.trans hn) hq)

/-- Retain the signed total-mass row for any standard upper Moebius function.
The main term uses the full divisor sum, and is ready for Rosser's multiplicative polynomial. -/
theorem signed_box_of_upperMoebius (Y a b c Q : ℝ) {P : ℕ} (v : ℕ → ℝ) (hP : 0 < P)
    (hodd : P.Coprime 2) (hu : BoundingSieve.IsUpperMoebius v)
    (hsupp : ∀ d : ℕ, d ∣ P → Q < (d:ℝ) → v d = 0) :
    siftedBoxCount Y a b c P ≤
      ((boxTriples Y a b c).card : ℝ) * (∑ d ∈ P.divisors, v d / d.totient) +
      ∑ d ∈ boxModuli Q, (if d ∣ P then v d else 0) *
        (residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient) := by
  refine (sifted_box_le_weighted_residues Y a b c Q P v
    (upper_on_sieve_of_upperMoebius hP hodd hu hsupp)).trans_eq ?_
  rw [supported_divisor_sum hP hodd (v := fun d => v d / d.totient)
      (fun d hd hq => by simp [hsupp d hd hq]), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ∣ P <;> simp only [if_pos, if_neg, hd, not_false_eq_true] <;> ring

/-- A concrete signed one-row inequality for the sieve with 3 and 5; no analytic input. -/
theorem two_prime_box_upper (Y a b c Q : ℝ) (hQ : 15 ≤ Q) :
    siftedBoxCount Y a b c 15 ≤ ((boxTriples Y a b c).card : ℝ) * (3/8) +
      totalBoxRow Y a b c Q 15 (exactSieveWeight 15) := by
  have hu := exact_weight_upper (P := 15) (by decide) (by decide) (by simpa using hQ)
  have hu' : UpperOnSieveDivisors Q 15
      (fun d => ∑ _l : Fin 1, (exactSieveWeight 15 d).re) := by simpa using hu
  have hh := signed_sieve_of_upper_divisors Y a b c Q 15 1
    (fun _ => exactSieveWeight 15) hu'
  simpa [exact_weight_fifteen_main hQ] using hh

/-- When Q ≥ 225 the signed row from the concrete two-prime inequality has Wu's
order-one factorization for *every* real splitting of Q. -/
theorem two_prime_weight_all_splits {Q : ℝ} (hQ : 225 ≤ Q) :
    WellFactorableOne Q (exactSieveWeight 15) :=
  exact_weight_wellFactorable (by decide) (by norm_num; exact hQ)

/-- At z=√(Y^theta) the main coefficient in the box is 4 C / theta.
This algebraic calibration accepts the Mertens constant and F(2) in matching units. -/
theorem linear_box_leading_identity {Y θ : ℝ} (hY : 1 < Y) (hθ : 0 < θ) (C γ : ℝ) :
    (2*C*Real.exp (-γ) / log (Real.sqrt (Y^θ))) * Real.exp γ =
      (4*C/θ) / log Y := by
  rw [Real.log_sqrt (Real.rpow_nonneg (zero_lt_one.trans hY).le _), Real.log_rpow (zero_lt_one.trans hY),
    Real.exp_neg]
  have hlog := (Real.log_pos hY).ne'
  field_simp [hθ.ne', hlog, (Real.exp_pos γ).ne']
  <;> ring


/-- The lower dyadic endpoints ensure that every prime shift in the box is counted at the
linear-sieve cutoff z = sqrt(Q), including equality at either real cutoff. -/
theorem prime_box_at_sqrt_level {Y a b c θ : ℝ} (hY : 4 ≤ Y) (hsum : a+b+c = 1) (hθ : θ ≤ 1) :
    (((boxTriples Y a b c).filter (fun t => (tripleProduct t - 2).Prime)).card : ℝ) =
      primeShiftBoxCount Y a b c (Real.sqrt (Y^θ)) := by
  classical
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hQ : Y^θ ≤ Y := by simpa using Real.rpow_le_rpow_of_exponent_le hY1 hθ
  have hroot : Real.sqrt (Y^θ) ≤ Y-2 := by
    apply (Real.sqrt_le_sqrt hQ).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY1)]
  apply congrArg (fun s : Finset (ℕ × ℕ × ℕ) => (s.card : ℝ))
  ext t
  constructor
  · intro ht
    obtain ⟨hB, hp⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hB,hp,?_⟩
    obtain ⟨h1,h23⟩ := Finset.mem_product.mp hB
    obtain ⟨h2,h3⟩ := Finset.mem_product.mp h23
    have hbnd (v : ℝ) (p : ℕ) (hv : p ∈ boxPrimes v) : v ≤ (p:ℝ) :=
      (Finset.mem_filter.mp hv).2.1.le
    have hm : Y ≤ (tripleProduct t : ℝ) := by
      have hprod : Y^a*Y^b*Y^c = Y := by
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, hsum, Real.rpow_one]
      rw [← hprod]
      unfold tripleProduct
      push_cast
      exact mul_le_mul (mul_le_mul (hbnd _ _ h1) (hbnd _ _ h2)
        (Real.rpow_nonneg hY0.le _) (Nat.cast_nonneg _)) (hbnd _ _ h3)
        (Real.rpow_nonneg hY0.le _) (by positivity)
    rw [Nat.cast_sub (two_le_box_product Y a b c hB), Nat.cast_ofNat]
    linarith
  · intro ht
    obtain ⟨hB,hp,_⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hB,hp⟩

/-- Exact decomposition of the one-dimensional admissible local factors. -/
theorem odd_linear_product_factorization (S : Finset ℕ) (hS : ∀ p ∈ S, 2 < p) :
    (∏ p ∈ S, (1 - 1 / ((p:ℝ)-1))) =
      (∏ p ∈ S, (1 - 1 / (p:ℝ))) * (∏ p ∈ S, (1 - 1 / ((p:ℝ)-1)^2)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (2:ℝ) < p := by exact_mod_cast hS p hp
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp [h₀,h₁]
  <;> ring


/-- Real cutoff, strict at prime endpoints, with 2 omitted as in Wu's sieve. -/
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)

theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩

noncomputable def oddSieveProduct (z : ℝ) : ℕ := ∏ p ∈ oddSievePrimes z, p

/-- The actual sieve product satisfies every mask condition required of P in the box bound. -/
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

/-- With the genuine strict cutoff all three parameters of the finite sieve bridge are certified. -/
theorem prime_shift_le_actual_sieve (Y a b c z : ℝ) :
    primeShiftBoxCount Y a b c z ≤ siftedBoxCount Y a b c (oddSieveProduct z) := by
  have hp := odd_sieve_product_properties z
  apply prime_shift_box_le_sifted Y a b c z hp.1.ne_zero
  intro p hmem
  rw [hp.2.2] at hmem
  exact (mem_oddSievePrimes.mp hmem).2.2


/-- At the fixed H2 parameters the only sieve hypotheses in this form are about the
coefficient family on integers: its divisor test, its total inverse-totient polynomial,
and its convolution factorizations. No prime-box inequality is assumed. -/
theorem fixed_prime_box_of_weights (hw : WuBoxBound (1/20) (1/896) 30) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      1/20 ≤ a → 1/20 ≤ b → 1/20 ≤ c → a+b+c = 1 →
      let Q := Y^(73/128:ℝ)
      let D := ⌊Q⌋₊
      let z := Real.sqrt Q
      let P := oddSieveProduct z
      let M : ℝ := (boxTriples Y a b c).card
      ∀ (H L : ℕ) (main : ℝ) (w : Fin L → ArithmeticFunction ℂ),
      0 < H → H ≤ D → (∀ l, WellFactorableOne Q (w l)) →
      UpperOnSieveDivisors Q P (fun d => ∑ l, (w l d).re) →
      (∑ l, sieveMainRow Q P (w l)) ≤ main →
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t-2).Prime)).card : ℝ) ≤
        M*main + (L:ℝ) * (squareSieveRowError D H Y M (C*Y/(log Y)^(30:ℝ)) +
        M * (((Nat.log 2 D:ℝ) + 1) * (1 + log (D:ℝ)) * (3 / Y^(1/20:ℝ)))) := by
  obtain ⟨C,hC,hB⟩ := prime_box_upper_of_wu (1/20) (1/896) 30 hw
  have hθ : (4/7:ℝ)-1/896 = 73/128 := by norm_num
  rw [hθ] at hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hB,eventually_ge_atTop (4:ℝ)] with Y hY hY4
  intro a b c ha hb hc hsum
  dsimp only
  intro H L main w hH hHD hwf hu hm
  let Q := Y^(73/128:ℝ)
  let z := Real.sqrt Q
  let P := oddSieveProduct z
  have hP := odd_sieve_product_properties z
  have hz : ∀ p ∈ P.primeFactors, (p:ℝ) < z := by
    intro p hp
    rw [hP.2.2] at hp
    exact (mem_oddSievePrimes.mp hp).2.2
  rw [prime_box_at_sqrt_level hY4 hsum (by norm_num : (73/128:ℝ) ≤ 1)]
  apply hY a b c ha hb hc hsum P H L z main w hP.1 hz hH hHD hwf
  refine (signed_sieve_of_upper_divisors Y a b c Q P L w hu).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) le_rfl


/-- Single-box form of the transfer. The distribution hypothesis is asked only for
this tuple of exponents, at this scale Y, and at the actual level Q. -/
theorem prime_box_upper_at {Y a b c Q U E z main : ℝ} {P H L : ℕ} (hY : 0 < Y)
    (hsum : a+b+c=1) (hU : 0 < U) (ha : U ≤ Y^a) (hb : U ≤ Y^b) (hc : U ≤ Y^c)
    (hP : Squarefree P) (hz : ∀ p ∈ P.primeFactors, (p:ℝ) < z)
    (hH : 0 < H) (hHD : H ≤ ⌊Q⌋₊) (weights : Fin L → ArithmeticFunction ℂ)
    (hwf : ∀ l, WellFactorableOne Q (weights l))
    (hlocal : ∀ w : ArithmeticFunction ℂ, WellFactorableOne Q w →
      ‖∑ d ∈ boxModuli Q, w d * primeBoxDiscrepancy Y a b c d‖ ≤ E)
    (hupper : siftedBoxCount Y a b c P ≤ ((boxTriples Y a b c).card : ℝ)*main +
      ∑ l, totalBoxRow Y a b c Q P (weights l)) :
    let D := ⌊Q⌋₊
    let M : ℝ := (boxTriples Y a b c).card
    primeShiftBoxCount Y a b c z ≤ M*main + (L:ℝ) *
      (squareSieveRowError D H Y M E +
        M * (((Nat.log 2 D:ℝ) + 1) * (1 + log (D:ℝ)) * (3 / U))) := by
  let D := ⌊Q⌋₊
  let M : ℝ := (boxTriples Y a b c).card
  let R := squareSieveRowError D H Y M E
  let F := M * (((Nat.log 2 D:ℝ) + 1) * (1 + log (D:ℝ)) * (3 / U))
  have hs (d : ℕ) (hd : d ∈ boxModuli Q) : 0 < d ∧ d ≤ D :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have hmass := box_coprime_loss Y a b c U (boxModuli Q) (hH.trans_le hHD) hs hU ha hb hc
  have hrow (l : Fin L) : totalBoxRow Y a b c Q P (weights l) ≤ R + F := by
    apply (total_box_row_le Y a b c (boxModuli Q) P (weights l) (hwf l).1.2).trans
    refine add_le_add ?_ hmass
    exact signed_sieve_error hP hH hHD (by positivity) (by norm_num) (boxModuli Q)
      (fun d hd => (hs d hd).1.ne') (fun d hd => (hs d hd).2) (weights l) _ (hwf l) hlocal
      (fun _ hd hd' => primeBoxDiscrepancy_majorant hY hsum hd hd')
  refine ((prime_shift_box_le_sifted Y a b c z hP.ne_zero hz).trans hupper).trans ?_
  apply add_le_add le_rfl
  refine (Finset.sum_le_sum (s := Finset.univ) (fun l _ => hrow l)).trans ?_
  simp [nsmul_eq_mul, mul_add, R, F, D, M]

/-- Restrict the fixed-level bound to the short-exponent interval used by the bilinear
distribution estimate. The optional selection predicate can restrict the other exponents
or the scale further. C is identical in the premise and the conclusion. -/
theorem prime_box_on_short_window (C : ℝ) (select : ℝ → ℝ → ℝ → ℝ → Prop)
    (hdist : ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, select Y a b c →
      9/100 ≤ a → a ≤ 21/100 → 1/20 ≤ b → 1/20 ≤ c → a+b+c=1 →
      let Q := Y^(73/128:ℝ)
      ∀ w : ArithmeticFunction ℂ, WellFactorableOne Q w →
        ‖∑ d ∈ boxModuli Q, w d * primeBoxDiscrepancy Y a b c d‖ ≤ C*Y/(log Y)^(30:ℝ)) :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, select Y a b c →
      9/100 ≤ a → a ≤ 21/100 → 1/20 ≤ b → 1/20 ≤ c → a+b+c=1 →
      let Q := Y^(73/128:ℝ)
      let D := ⌊Q⌋₊
      let P := oddSieveProduct (Real.sqrt Q)
      let M : ℝ := (boxTriples Y a b c).card
      ∀ (H L : ℕ) (main : ℝ) (w : Fin L → ArithmeticFunction ℂ),
      0 < H → H ≤ D → (∀ l, WellFactorableOne Q (w l)) →
      siftedBoxCount Y a b c P ≤ M*main + ∑ l, totalBoxRow Y a b c Q P (w l) →
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t-2).Prime)).card : ℝ) ≤
        M*main + (L:ℝ) * (squareSieveRowError D H Y M (C*Y/(log Y)^(30:ℝ)) +
        M * (((Nat.log 2 D:ℝ) + 1) * (1 + log (D:ℝ)) * (3 / Y^(1/20:ℝ)))) := by
  filter_upwards [hdist, eventually_ge_atTop (4:ℝ)] with Y hlocal hY
  intro a b c hselect hav ha' hb hc hsum
  dsimp only
  intro H L main w hH hHD hwf hu
  let Q := Y^(73/128:ℝ)
  let z := Real.sqrt Q
  let P := oddSieveProduct z
  have h1 : 1 ≤ Y := by linarith
  have h0 : 0 < Y := zero_lt_one.trans_le h1
  have ha : 1/20 ≤ a := by linarith
  have hP := odd_sieve_product_properties z
  have hz : ∀ p ∈ P.primeFactors, (p:ℝ) < z := by
    intro p hp
    rw [hP.2.2] at hp
    exact (mem_oddSievePrimes.mp hp).2.2
  rw [prime_box_at_sqrt_level hY hsum (by norm_num : (73/128:ℝ) ≤ 1)]
  exact prime_box_upper_at h0 hsum (Real.rpow_pos_of_pos h0 (1/20:ℝ))
    (Real.rpow_le_rpow_of_exponent_le h1 ha) (Real.rpow_le_rpow_of_exponent_le h1 hb)
    (Real.rpow_le_rpow_of_exponent_le h1 hc) hP.1 hz hH hHD w hwf
    (hlocal a b c hselect hav ha' hb hc hsum) hu


end TwinH2

