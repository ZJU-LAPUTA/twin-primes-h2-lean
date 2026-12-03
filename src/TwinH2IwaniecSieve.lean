import TwinH2IwaniecComplex
import TwinH2IwaniecProduct
import MathlibNt.SieveTheory.LiLiuFouvryG9ProgressionDensityDimension

/-!
# The constructed Iwaniec family in the exact H2 box convention

The finite family comes from the proved geometric-box construction. Its cardinality
is bounded independently of the scale and the box angles. The signed remainders
are kept intact and only their summation carrier is changed using level support.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace TwinH2.Iwaniec

open MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

noncomputable def upperTags (Q ε : ℝ) : Finset (List ℕ) :=
  externalTags true (oddSievePrimes (Real.sqrt Q))
    (externalInternalLevel Q ε) ε (Real.sqrt Q)

noncomputable def upperWeight (Q ε : ℝ) (t : List ℕ) : ArithmeticFunction ℂ :=
  toComplex (externalTerm true (oddSievePrimes (Real.sqrt Q))
    (externalInternalLevel Q ε) ε (Real.sqrt Q) t)

private theorem two_le_product {Y a b c : ℝ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ boxTriples Y a b c) : 2 ≤ tripleProduct t := by
  obtain ⟨h1, h23⟩ := mem_product.mp ht
  obtain ⟨h2, h3⟩ := mem_product.mp h23
  have hp := (mem_filter.mp h1).2.2.two_le
  have hq := (mem_filter.mp h2).2.2.two_le
  have hr := (mem_filter.mp h3).2.2.two_le
  exact (by decide : 2 ≤ 2 * 2 * 2).trans (Nat.mul_le_mul (Nat.mul_le_mul hp hq) hr)

theorem source_divisibility_box (Y a b c : ℝ) (d : ℕ) :
    sequenceDivisibility (boxTriples Y a b c) (fun t => tripleProduct t - 2) d =
      residueBoxCount Y a b c d := by
  classical
  unfold sequenceDivisibility
  calc
    _ = ∑ t ∈ boxTriples Y a b c,
        if tripleProduct t % d = 2 % d then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro t ht
      have hmod : (2 % d = tripleProduct t % d) ↔ d ∣ tripleProduct t - 2 :=
        Nat.modEq_iff_dvd' (two_le_product ht)
      have hiff : d ∣ tripleProduct t - 2 ↔ tripleProduct t % d = 2 % d := by
        simpa only [eq_comm] using hmod.symm
      simp only [hiff]
    _ = _ := Finset.sum_boole _ _

theorem source_sifted_box (Y a b c z : ℝ) :
    sequenceSifted (boxTriples Y a b c) (fun t => tripleProduct t - 2)
        (oddSievePrimes z) =
      siftedBoxCount Y a b c (oddSieveProduct z) := by
  classical
  exact Finset.sum_boole _ _

theorem source_remainder_box (Y a b c : ℝ) (d : ℕ) :
    sequenceRemainder (boxTriples Y a b c) (fun t => tripleProduct t - 2)
        ((boxTriples Y a b c).card : ℝ) (primeDensity (progressionOmega 1)) d =
      residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient := by
  rw [sequenceRemainder, source_divisibility_box, primeDensity_progressionOmega_apply]
  simp [progressionDensity, div_eq_mul_inv]

/-- Full divisors and the original H2 modulus carrier give the same signed row.
The coefficient is not masked or redefined. -/
theorem divisor_row_eq_total (Y a b c Q : ℝ) {P : ℕ}
    (hP : 0 < P) (hodd : P.Coprime 2) (f : ArithmeticFunction ℝ)
    (hs : SupportedAt f Q) :
    (∑ d ∈ P.divisors, f d *
      (residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient)) =
      totalBoxRow Y a b c Q P (toComplex f) := by
  classical
  rw [supported_divisor_sum hP hodd (v := fun d => f d *
    (residueBoxCount Y a b c d - ((boxTriples Y a b c).card : ℝ) / d.totient))
    (fun d _ hd => by
      have hz : f d = 0 := by
        by_contra hn
        exact (not_le_of_gt hd) (hs d hn)
      simp only [hz, zero_mul])]
  unfold totalBoxRow
  apply sum_congr rfl
  intro d _
  by_cases hd : d ∣ P <;> simp [maskedSieveWeight, hd]

/-- An actual bounded family and its genuine F(2) main term. The constants C, K
are chosen before epsilon, Q, the sequence scale, and all three box angles. -/
theorem exists_upper_family_box :
    ∃ C K : ℝ, 0 < C ∧ 1 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 8 →
      ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
        ((upperTags Q ε).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) ∧
        (∀ t ∈ upperTags Q ε, WellFactorableOne Q (upperWeight Q ε t)) ∧
        ∀ Y a b c : ℝ,
          siftedBoxCount Y a b c (oddSieveProduct (Real.sqrt Q)) ≤
            ((boxTriples Y a b c).card : ℝ) * oddDensity (Real.sqrt Q) *
              (Real.exp Real.eulerMascheroniConstant +
                C * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
                  Real.log Q ^ (-(1 / 3 : ℝ)))) +
              ∑ t ∈ upperTags Q ε,
                totalBoxRow Y a b c Q (oddSieveProduct (Real.sqrt Q)) (upperWeight Q ε t) := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_external_sieve_common_family (ι := ℕ × ℕ × ℕ)
  obtain ⟨K, hK, hdim⟩ := exists_progressionOmega_dimensionOneProductBound
  refine ⟨C, K, hC, hK, ?_⟩
  intro ε hε hε8
  obtain ⟨Q₀, hQ₀, hmain⟩ := hmain ε hε hε8
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ
  let z := Real.sqrt Q
  let P := oddSievePrimes z
  have hQ4 : 4 ≤ Q := hQ₀.trans hQ
  have hQ0 : 0 < Q := by linarith
  have hz : 2 ≤ z := by
    dsimp [z]
    nlinarith [Real.sq_sqrt hQ0.le, Real.sqrt_nonneg Q]
  have hP : ∀ p ∈ P, p.Prime ∧ 2 < p :=
    fun p hp => ⟨(mem_oddSievePrimes.mp hp).1, (mem_oddSievePrimes.mp hp).2.1⟩
  have hcut : ∀ p ∈ P, (p : ℝ) < z :=
    fun p hp => (mem_oddSievePrimes.mp hp).2.2
  obtain ⟨hfamily, hsieve⟩ := hmain Q hQ P (fun p hp => (hP p hp).1)
    (progressionOmega 1) (progressionOmega_isMultiplicative 1)
    (fun p hp => progressionOmega_prime_nonneg_lt_one 1 (hP p hp).1 (hP p hp).2)
    z hz le_rfl hcut K (by linarith) (hdim 1 P hP)
  have hV : (∏ p ∈ P, (1 - progressionOmega 1 p / (p : ℝ))) = oddDensity z := by
    apply prod_congr rfl
    intro p hp
    change 1 - primeDensity (progressionOmega 1) p = _
    rw [primeDensity_progressionOmega_apply, progressionDensity_prime 1 (hP p hp).1]
    simp
  have hcoord : Real.log Q / Real.log z = 2 := by
    dsimp [z]
    rw [Real.log_sqrt hQ0.le]
    have hlog : Real.log Q ≠ 0 := (Real.log_pos (by linarith : 1 < Q)).ne'
    field_simp
  have hF : jr1965F 2 = Real.exp Real.eulerMascheroniConstant := by
    rw [jr1965F_initial le_rfl]
    ring
  refine ⟨(hfamily true).1, ?_, ?_⟩
  · intro t ht
    exact toComplex_wellFactorable ((hfamily true).2 t ht)
  · intro Y a b c
    have h := (hsieve (boxTriples Y a b c) (fun t => tripleProduct t - 2)
      ((boxTriples Y a b c).card : ℝ) (Nat.cast_nonneg _)).2
    rw [source_sifted_box, hV, hcoord, hF] at h
    have hrows :
        externalRemainder true P (externalInternalLevel Q ε) ε z
          (boxTriples Y a b c) (fun t => tripleProduct t - 2)
          ((boxTriples Y a b c).card : ℝ) (primeDensity (progressionOmega 1)) =
        ∑ t ∈ upperTags Q ε,
          totalBoxRow Y a b c Q (oddSieveProduct z) (upperWeight Q ε t) := by
      unfold externalRemainder
      apply sum_congr rfl
      intro t ht
      simp_rw [source_remainder_box]
      have hp := odd_sieve_product_properties z
      exact divisor_row_eq_total Y a b c Q (Nat.pos_of_ne_zero hp.1.ne_zero) hp.2.1
        _ ((hfamily true).2 t ht).2.2.1
    rw [hrows] at h
    exact h


/-- The constructed family has an arbitrarily small fixed perturbation of F(2).
Its epsilon and cardinality constant are chosen before the scale. -/
theorem exists_upper_family_F2_loss {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∀ᶠ Q : ℝ in atTop,
      ((upperTags Q ε).card : ℝ) < exp (8 * (ε⁻¹) ^ 3) ∧
      (∀ t ∈ upperTags Q ε, WellFactorableOne Q (upperWeight Q ε t)) ∧
      ∀ Y a b c : ℝ,
        siftedBoxCount Y a b c (oddSieveProduct (Real.sqrt Q)) ≤
          ((boxTriples Y a b c).card : ℝ) * oddDensity (Real.sqrt Q) *
            (exp Real.eulerMascheroniConstant + τ) +
          ∑ t ∈ upperTags Q ε,
            totalBoxRow Y a b c Q (oddSieveProduct (Real.sqrt Q)) (upperWeight Q ε t) := by
  obtain ⟨C, K, hC, hK, hsource⟩ := exists_upper_family_box
  let ε := min (1 / 16 : ℝ) (τ / (2 * C))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε8 : ε < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  have hCε : C * ε ≤ τ / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp
      (min_le_right (1 / 16 : ℝ) (τ / (2 * C)))
    dsimp only [ε]
    nlinarith
  obtain ⟨Q₀, _, hsource⟩ := hsource ε hε hε8
  let T := (ε ^ 8)⁻¹ * exp (6 * K + 2)
  have htail : Tendsto (fun Q : ℝ =>
      (C * T) * log Q ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        Real.tendsto_log_atTop).const_mul (C * T))
  refine ⟨ε, hε, hε8, ?_⟩
  filter_upwards [htail.eventually_lt_const (half_pos hτ),
    eventually_ge_atTop Q₀] with Q hsmall hQ
  obtain ⟨hcard, hw, hbox⟩ := hsource Q hQ
  have herr : C * (ε + (ε ^ 8)⁻¹ * exp (6 * K + 2) *
      log Q ^ (-(1 / 3 : ℝ))) ≤ τ := by
    dsimp only [T] at hsmall
    nlinarith
  refine ⟨hcard, hw, ?_⟩
  intro Y a b c
  apply (hbox Y a b c).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl herr)
    (mul_nonneg (Nat.cast_nonneg _) (oddDensity_nonneg _))

/-- The genuine bounded family at level Y^theta has the required leading
constant, in total box-mass units. Every quantitative choice precedes all
three angle parameters. This theorem has no distribution assumption. -/
theorem exists_upper_family_box_main {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∀ᶠ Y : ℝ in atTop,
      let Q := Y ^ θ
      ((upperTags Q ε).card : ℝ) < exp (8 * (ε⁻¹) ^ 3) ∧
      (∀ t ∈ upperTags Q ε, WellFactorableOne Q (upperWeight Q ε t)) ∧
      ∀ a b c : ℝ,
        siftedBoxCount Y a b c (oddSieveProduct (Real.sqrt Q)) ≤
          ((boxTriples Y a b c).card : ℝ) *
            ((4 * (11011 / 16384 : ℝ) / θ + δ) / log Y) +
          ∑ t ∈ upperTags Q ε,
            totalBoxRow Y a b c Q (oddSieveProduct (Real.sqrt Q)) (upperWeight Q ε t) := by
  obtain ⟨τ, hτ, hmain⟩ := exists_odd_density_F2_main hθ hδ
  obtain ⟨ε, hε, hε8, hfamily⟩ := exists_upper_family_F2_loss hτ
  refine ⟨ε, hε, hε8, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hθ).eventually hfamily, hmain]
    with Y hfamily hmain
  dsimp only
  obtain ⟨hcard, hw, hbox⟩ := hfamily
  refine ⟨hcard, hw, ?_⟩
  intro a b c
  apply (hbox Y a b c).trans
  apply add_le_add _ le_rfl
  calc
    _ = ((boxTriples Y a b c).card : ℝ) *
        (oddDensity (Real.sqrt (Y ^ θ)) * (exp Real.eulerMascheroniConstant + τ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)

end TwinH2.Iwaniec

#print axioms TwinH2.Iwaniec.exists_upper_family_box
#print axioms TwinH2.Iwaniec.exists_upper_family_box_main
