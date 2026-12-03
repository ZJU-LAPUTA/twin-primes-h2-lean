import H2PBasic
import TwinH2PrimeCentering

/-! Finite prime intervals and centered endpoint estimates for the SW input. -/

open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion

namespace TwinH2.PrimeConditions

noncomputable def endpointPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime

noncomputable def shortPrimeInterval (u v : ℝ) : Finset ℕ :=
  endpointPrimes v \ endpointPrimes u

noncomputable def centeredPrimeEndpoint (x : ℝ) (q r : ℕ) : ℝ :=
  ∑ p ∈ endpointPrimes x, classDefect q r p

theorem endpointPrimes_prime {x : ℝ} {p : ℕ} (hp : p ∈ endpointPrimes x) : p.Prime :=
  (mem_filter.mp hp).2

theorem endpointPrimes_mono {u v : ℝ} (huv : u ≤ v) :
    endpointPrimes u ⊆ endpointPrimes v := by
  apply filter_subset_filter
  exact Icc_subset_Icc_right (Nat.floor_mono huv)

theorem mem_endpointPrimes {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ endpointPrimes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hI, hP⟩ := mem_filter.mp hp
    exact ⟨hP, (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP, hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le, Nat.le_floor hpx⟩, hP⟩

theorem mem_shortPrimeInterval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (p : ℕ) :
    p ∈ shortPrimeInterval u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  constructor
  · intro hp
    obtain ⟨hpv, hpu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP, hv⟩ := (mem_endpointPrimes (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_, hv⟩
    exact lt_of_not_ge (fun h => hpu ((mem_endpointPrimes hu p).mpr ⟨hP, h⟩))
  · rintro ⟨hP, hpu, hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_endpointPrimes (hu.trans huv) p).mpr ⟨hP, hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((mem_endpointPrimes hu p).mp h).2

theorem endpointPrimes_card (x : ℝ) :
    ((endpointPrimes x).card : ℝ) = BombieriVinogradov.primeCounting x := by
  change (primeGlobalNat ⌊x⌋₊ : ℝ) = (Nat.primeCounting ⌊x⌋₊ : ℝ)
  rw [primeGlobalNat_eq_primeCounting]

theorem endpointPrimes_residue_card {x : ℝ} (hx : 0 ≤ x) (q r : ℕ) :
    ((endpointPrimes x).filter (fun p => p % q = r % q)).card =
      Real.primeCountingZMod x q (r : ZMod q) := by
  rw [← primeProgressionNat_eq_primeCountingZMod hx]
  unfold endpointPrimes primeProgressionNat
  rw [filter_filter]
  congr 1
  ext p
  simp only [mem_filter, ZMod.natCast_eq_natCast_iff, Nat.ModEq]

theorem ordinaryDefect_endpoint {x : ℝ} (hx : 0 ≤ x) {q r : ℕ} (hr : r.Coprime q) :
    |ordinaryDefect (endpointPrimes x) q r| =
      BombieriVinogradov.primeDiscrepancy x q (ZMod.unitOfCoprime r hr) := by
  unfold ordinaryDefect BombieriVinogradov.primeDiscrepancy
  rw [endpointPrimes_residue_card hx, endpointPrimes_card, ZMod.coe_unitOfCoprime]

theorem primeFactors_card_le (q : ℕ) : q.primeFactors.card ≤ q := by
  have hsub : q.primeFactors ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hpP, hpq, hq⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨hpP.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero hq) hpq⟩
  calc
    _ ≤ (Icc 1 q).card := card_le_card hsub
    _ = q := by simp

theorem centeredPrimeEndpoint_le_ordinary {x : ℝ} {q r : ℕ} (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| + q := by
  have h := short_prime_two_corrections (endpointPrimes x)
    (fun p hp => endpointPrimes_prime hp) hq (by decide : (1 : ℕ) ≠ 0) r
  have h' : |centeredPrimeEndpoint x q r| ≤ |ordinaryDefect (endpointPrimes x) q r| +
      (q.primeFactors.card : ℝ) / q.totient := by
    simpa [centeredPrimeEndpoint] using h
  have hφ : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hcorrection : (q.primeFactors.card : ℝ) / q.totient ≤ q := by
    calc
      _ ≤ (q.primeFactors.card : ℝ) := div_le_self (Nat.cast_nonneg _) hφ
      _ ≤ (q : ℝ) := by exact_mod_cast primeFactors_card_le q
  exact h'.trans (add_le_add le_rfl hcorrection)

theorem centeredPrimeEndpoint_trivial {x : ℝ} (hx : 0 ≤ x) {q r : ℕ}
    (hq : 0 < q) :
    |centeredPrimeEndpoint x q r| ≤ x / q + 1 + 2*x / Real.sqrt q := by
  classical
  let s := endpointPrimes x
  have hAP : (((s.filter (fun p => p % q = r % q)).card : ℕ) : ℝ) ≤ x / q + 1 := by
    dsimp only [s]
    rw [endpointPrimes_residue_card hx]
    exact primeCountingZMod_le hx hq _
  have htotal : ((s.filter (fun p => p.Coprime q)).card : ℝ) ≤ x := by
    calc
      _ ≤ (s.card : ℝ) := by exact_mod_cast card_filter_le s (fun p : ℕ => p.Coprime q)
      _ = BombieriVinogradov.primeCounting x := endpointPrimes_card x
      _ ≤ x := primeCounting_le hx
  have hsum : centeredPrimeEndpoint x q r =
      ((s.filter (fun p => p % q = r % q)).card : ℝ) -
        ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
    simp only [centeredPrimeEndpoint, classDefect, s, sum_sub_distrib,
      ← sum_div, sum_boole]
  rw [hsum]
  calc
    _ ≤ |((s.filter (fun p => p % q = r % q)).card : ℝ)| +
      |((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient| := abs_sub _ _
    _ = ((s.filter (fun p => p % q = r % q)).card : ℝ) +
      ((s.filter (fun p => p.Coprime q)).card : ℝ) / q.totient := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (x / q + 1) + x / (q.totient : ℝ) :=
      add_le_add hAP (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg _))
    _ ≤ (x / q + 1) + 2*x / Real.sqrt q := by
      apply add_le_add le_rfl
      have hφ := mul_le_mul_of_nonneg_left (reciprocal_totient_le_two_div_sqrt hq) hx
      convert hφ using 1 <;> ring

theorem centeredPrimeInterval_eq_sub {u v : ℝ} (huv : u ≤ v) (q r : ℕ) :
    (∑ p ∈ shortPrimeInterval u v, classDefect q r p) =
      centeredPrimeEndpoint v q r - centeredPrimeEndpoint u q r := by
  exact sum_sdiff_eq_sub (endpointPrimes_mono huv)

theorem primeFactors_card_le_divisors_card {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors.card ≤ d.divisors.card := by
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hd⟩

theorem divisors_card_pos {d : ℕ} (hd : d ≠ 0) : 0 < d.divisors.card := by
  apply card_pos.mpr
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hd⟩⟩

#print axioms centeredPrimeEndpoint_trivial
#print axioms centeredPrimeInterval_eq_sub

end TwinH2.PrimeConditions
