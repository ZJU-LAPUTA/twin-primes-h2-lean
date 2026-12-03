import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Finite harmonic Cauchy--Schwarz on the two overlapping smooth cutoffs
covering the true long-prime-pair support. -/
-- Credit: @ZJU-LAPUTA
-- The smooth cutoff and its finite support are adapted from goldbach-lean.
-- The finite harmonic-sum estimate is adapted from Bombieri-Vinogradov in Lean.
-- Both sources are distributed under the Apache License, version 2.0.
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def classDefect (q r p : ℕ) : ℝ :=
  (if p % q = r % q then 1 else 0) -
    (if p.Coprime q then 1 else 0) / (q.totient : ℝ)
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
noncomputable def endpointPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
noncomputable def shortPrimeInterval (u v : ℝ) : Finset ℕ :=
  endpointPrimes v \ endpointPrimes u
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
end TwinH2.PrimeConditions
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
def OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
noncomputable def boxModuli (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime 2)
noncomputable def boxTriples (Y a b c : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (boxPrimes (Y^a)).product ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
def tripleProduct (t : ℕ × ℕ × ℕ) : ℕ := t.1*t.2.1*t.2.2
noncomputable def primeBoxDiscrepancy (Y a b c : ℝ) (d : ℕ) : ℂ := by
  classical
  let triples := boxTriples Y a b c
  exact ((triples.filter (fun t => tripleProduct t % d = 2 % d)).card : ℂ) -
    ((triples.filter (fun t => (tripleProduct t).Coprime d)).card : ℂ)/(d.totient : ℂ)
end TwinH2
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem boxPrimes_eq_shortPrimeInterval {T : ℝ} (hT : 0 ≤ T) :
    TwinH2.boxPrimes T = shortPrimeInterval T (2*T) := by
  classical
  ext p
  rw [mem_shortPrimeInterval hT (by linarith)]
  simp only [TwinH2.boxPrimes, mem_filter, mem_Icc, Nat.le_floor_iff (by positivity : 0 ≤ 2*T)]
  constructor
  · rintro ⟨⟨_,hp2⟩,hp1,hp⟩
    exact ⟨hp,hp1,hp2⟩
  · rintro ⟨hp,hp1,hp2⟩
    exact ⟨⟨hp.one_le,hp2⟩,hp1,hp⟩
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
noncomputable def primePairCoefficient (u v : ℝ) (n : ℕ) : ℂ :=
  ((((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)).filter
    (fun t => t.1*t.2=n)).card : ℂ)
theorem mem_boxPrimes_data {T : ℝ} (hT : 0 ≤ T) {p : ℕ}
    (hp : p ∈ TwinH2.boxPrimes T) :
    p.Prime ∧ T < (p:ℝ) ∧ (p:ℝ) ≤ 2*T := by
  rw [boxPrimes_eq_shortPrimeInterval hT] at hp
  exact (mem_shortPrimeInterval hT (by linarith) p).mp hp
theorem prime_pair_product_mem_range {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {t : ℕ×ℕ}
    (ht : t ∈ (TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)) :
    t.1*t.2 ∈ Icc 1 ⌊4*u*v⌋₊ := by
  obtain ⟨ht1,ht2⟩ := mem_product.mp ht
  obtain ⟨hp1,_,hp1hi⟩ := mem_boxPrimes_data hu ht1
  obtain ⟨hp2,_,hp2hi⟩ := mem_boxPrimes_data hv ht2
  have hprod : ((t.1*t.2:ℕ):ℝ) ≤ 4*u*v := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (2*u)*(2*v) := mul_le_mul hp1hi hp2hi (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  exact mem_Icc.mpr ⟨Nat.mul_pos hp1.pos hp2.pos,Nat.le_floor hprod⟩
theorem sum_product_fiber_count (s : Finset (ℕ×ℕ)) (S : Finset ℕ)
    (hS : ∀ t ∈ s, t.1*t.2 ∈ S) (F : ℕ → ℂ) :
    (∑ n ∈ S, ((s.filter (fun t => t.1*t.2=n)).card:ℂ)*F n) =
      ∑ t ∈ s, F (t.1*t.2) := by
  classical
  have he (n : ℕ) :
      ((s.filter (fun t => t.1*t.2=n)).card:ℂ)*F n =
        ∑ t ∈ s, if t.1*t.2=n then F (t.1*t.2) else 0 := by
    calc
      _ = ∑ _t ∈ s.filter (fun t => t.1*t.2=n), F n := by simp
      _ = ∑ t ∈ s.filter (fun t => t.1*t.2=n), F (t.1*t.2) := by
        apply sum_congr rfl
        intro t ht
        rw [(mem_filter.mp ht).2]
      _ = _ := sum_filter _ _
  calc
    _ = ∑ n ∈ S, ∑ t ∈ s, if t.1*t.2=n then F (t.1*t.2) else 0 :=
      sum_congr rfl (fun n _ => he n)
    _ = ∑ t ∈ s, ∑ n ∈ S, if t.1*t.2=n then F (t.1*t.2) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t ht
      simp [hS t ht]
theorem primePairCoefficient_sum {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (M : ℕ) (hM : ⌊4*u*v⌋₊ ≤ M) (F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 M, primePairCoefficient u v n * F n) =
      ∑ p ∈ TwinH2.boxPrimes u, ∑ q ∈ TwinH2.boxPrimes v, F (p*q) := by
  have hsupport (t : ℕ×ℕ)
      (ht : t ∈ (TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)) :
      t.1*t.2 ∈ Icc 1 M := by
    have hh := mem_Icc.mp (prime_pair_product_mem_range hu hv ht)
    exact mem_Icc.mpr ⟨hh.1,hh.2.trans hM⟩
  rw [← Finset.sum_product']
  exact sum_product_fiber_count _ _ hsupport F
end TwinH2.PrimeConditions
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
namespace TwinH2.PrimeConditions
theorem primePairCoefficient_norm_le_two {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    ‖primePairCoefficient u v n‖ ≤ 2 := by
  let F := ((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)).filter
    (fun t => t.1*t.2=n)
  have hcard : F.card ≤ 2 := by
    by_cases hF : F.Nonempty
    · obtain ⟨t, ht⟩ := hF
      obtain ⟨htpair, htn⟩ := mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := mem_product.mp htpair
      have htp := (mem_boxPrimes_data hu ht1).1
      have htq := (mem_boxPrimes_data hv ht2).1
      have hsub : F ⊆ {t, (t.2,t.1)} := by
        intro s hs
        obtain ⟨hspair, hsn⟩ := mem_filter.mp hs
        obtain ⟨hs1, hs2⟩ := mem_product.mp hspair
        have hsp := (mem_boxPrimes_data hu hs1).1
        have he : s.1*s.2=t.1*t.2 := hsn.trans htn.symm
        have hd : s.1 ∣ t.1*t.2 := by rw [← he]; exact dvd_mul_right _ _
        rcases hsp.dvd_mul.mp hd with hd | hd
        · have h1 : s.1=t.1 := (Nat.prime_dvd_prime_iff_eq hsp htp).mp hd
          have h2 : s.2=t.2 := by
            rw [h1] at he
            exact Nat.eq_of_mul_eq_mul_left htp.pos he
          exact mem_insert.mpr (Or.inl (Prod.ext h1 h2))
        · have h1 : s.1=t.2 := (Nat.prime_dvd_prime_iff_eq hsp htq).mp hd
          have h2 : s.2=t.1 := by
            rw [h1, mul_comm t.1 t.2] at he
            exact Nat.eq_of_mul_eq_mul_left htq.pos he
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext h1 h2)))
      apply (card_le_card hsub).trans
      simpa using (card_insert_le t ({(t.2,t.1)} : Finset (ℕ×ℕ)))
    · rw [not_nonempty_iff_eq_empty.mp hF]
      simp
  change ‖(F.card : ℂ)‖ ≤ 2
  rw [Complex.norm_natCast]
  exact_mod_cast hcard
theorem primePairCoefficient_energy_le {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (M : ℕ) :
    (∑ m ∈ Icc 1 M, ‖primePairCoefficient u v m‖ ^ 2) ≤ 4 * M := by
  calc
    _ ≤ ∑ _m ∈ Icc 1 M, (4 : ℝ) := by
      apply sum_le_sum
      intro m hm
      have h := primePairCoefficient_norm_le_two hu hv m
      have hn := norm_nonneg (primePairCoefficient u v m)
      nlinarith
    _ = _ := by simp; ring
theorem long_prime_pair_energy {Y a b c : ℝ} (hY : 0 < Y)
    (hsum : a+b+c=1) :
    (∑ m ∈ Icc 1 ⌊4*Y^(b+c)⌋₊,
      ‖primePairCoefficient (Y^b) (Y^c) m‖ ^ 2) ≤ 16 * Y ^ (1-a) := by
  apply (primePairCoefficient_energy_le (Real.rpow_nonneg hY.le _)
    (Real.rpow_nonneg hY.le _) _).trans
  have hfloor : (⌊4*Y^(b+c)⌋₊ : ℝ) ≤ 4*Y^(b+c) := Nat.floor_le (by positivity)
  have he : b+c=1-a := by linarith
  rw [he] at hfloor ⊢
  linarith
end TwinH2.PrimeConditions
end
end
section
open Finset Filter Real
open scoped BigOperators
namespace TwinH2.Dispersion
noncomputable section
def factorRange (R : ℝ) : Finset ℕ := Icc 1 ⌊R⌋₊
def rectangle (R S : ℝ) : Finset (ℕ × ℕ) :=
  (factorRange R).product (factorRange S)
private theorem factor_fibre {R S : ℝ} {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) {d : ℕ} (hd : d ≠ 0) :
    (∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 = d), f t.1*g t.2) = (f*g) d := by
  classical
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_subset
  · intro t ht
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp ht).2, hd⟩
  · rintro ⟨u,v⟩ ht hnot
    have huv : u*v = d := (Nat.mem_divisorsAntidiagonal.mp ht).1
    have hu : 1 ≤ u := by
      by_contra! h
      have : u = 0 := by omega
      simp [this, hd.symm] at huv
    have hv : 1 ≤ v := by
      by_contra! h
      have : v = 0 := by omega
      simp [this, hd.symm] at huv
    by_cases hR : R < (u : ℝ)
    · simp [hf.1 u hR]
    by_cases hS : S < (v : ℝ)
    · simp [hg.1 v hS]
    exact (hnot (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hu, Nat.le_floor (le_of_not_gt hR)⟩,
       mem_Icc.mpr ⟨hv, Nat.le_floor (le_of_not_gt hS)⟩⟩, huv⟩)).elim
theorem convolution_rectangle (Q R S : ℝ) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) (error : ℕ → ℂ) :
    ∑ d ∈ boxModuli Q, (f*g) d * error d =
      ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
        (f t.1 * g t.2) * error (t.1*t.2) := by
  classical
  calc
    _ = ∑ d ∈ boxModuli Q, ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 = d),
        (f t.1*g t.2) * error (t.1*t.2) := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      rw [← factor_fibre hf hg hd0, Finset.sum_mul]
      apply sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ = _ := Finset.sum_fiberwise_eq_sum_filter _ _ _ _
end
end TwinH2.Dispersion
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
def kernel (P D : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ d ∈ D, w d * (classDefect d 2 (m*n) : ℂ)
theorem classDefect_complex (d z : ℕ) :
    (classDefect d 2 z : ℂ) =
      (if z % d = 2 % d then (1 : ℂ) else 0) -
        (if z.Coprime d then (1 : ℂ) else 0) / (d.totient : ℂ) := by
  unfold classDefect
  split_ifs <;> push_cast <;> ring
theorem boxDiscrepancy_eq_classDefect_sum (Y a b c : ℝ) (d : ℕ) :
    TwinH2.primeBoxDiscrepancy Y a b c d =
      ∑ t ∈ TwinH2.boxTriples Y a b c,
        (classDefect d 2 (TwinH2.tripleProduct t) : ℂ) := by
  simp only [classDefect_complex, sum_sub_distrib, ← sum_div, sum_boole]
  rfl
theorem long_pair_times_short_sum {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M) (F : ℕ → ℂ) :
    (∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
      ∑ n ∈ TwinH2.boxPrimes (Y^a), F (m*n)) =
      ∑ t ∈ TwinH2.boxTriples Y a b c, F (TwinH2.tripleProduct t) := by
  have hM' : ⌊4*(Y^b)*(Y^c)⌋₊ ≤ M := by
    rw [mul_assoc, ← Real.rpow_add hY]
    exact hM
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ TwinH2.boxPrimes (Y^a),
        primePairCoefficient (Y^b) (Y^c) m * F (m*n) := by simp only [mul_sum]
    _ = ∑ n ∈ TwinH2.boxPrimes (Y^a), ∑ m ∈ Icc 1 M,
        primePairCoefficient (Y^b) (Y^c) m * F (m*n) := sum_comm
    _ = ∑ n ∈ TwinH2.boxPrimes (Y^a), ∑ p ∈ TwinH2.boxPrimes (Y^b),
        ∑ q ∈ TwinH2.boxPrimes (Y^c), F (p*q*n) := by
      apply sum_congr rfl
      intro n hn
      exact primePairCoefficient_sum (Real.rpow_nonneg hY.le _)
        (Real.rpow_nonneg hY.le _) M hM' _
    _ = _ := by
      symm
      unfold TwinH2.boxTriples TwinH2.tripleProduct
      refine (sum_product' (TwinH2.boxPrimes (Y^a))
        ((TwinH2.boxPrimes (Y^b)).product (TwinH2.boxPrimes (Y^c)))
        (fun n pq => F (n*pq.1*pq.2))).trans ?_
      apply sum_congr rfl
      intro n hn
      refine (sum_product' (TwinH2.boxPrimes (Y^b)) (TwinH2.boxPrimes (Y^c))
        (fun p q => F (n*p*q))).trans ?_
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      congr 1
      ring
theorem signed_error_eq_long_pair {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (D : Finset ℕ) (w : ℕ → ℂ) :
    (∑ d ∈ D, w d * TwinH2.primeBoxDiscrepancy Y a b c d) =
      ∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
        kernel (TwinH2.boxPrimes (Y^a)) D w m := by
  calc
    _ = ∑ d ∈ D, ∑ t ∈ TwinH2.boxTriples Y a b c,
        w d * (classDefect d 2 (TwinH2.tripleProduct t) : ℂ) := by
      simp only [boxDiscrepancy_eq_classDefect_sum, mul_sum]
    _ = ∑ t ∈ TwinH2.boxTriples Y a b c,
        ∑ d ∈ D, w d * (classDefect d 2 (TwinH2.tripleProduct t) : ℂ) := sum_comm
    _ = _ := by
      simpa only [kernel] using
        (long_pair_times_short_sum hY a b c M hM
          (fun z => ∑ d ∈ D, w d * (classDefect d 2 z : ℂ))).symm
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions
namespace TwinH2.Linnik
theorem norm_sum_mul_sq_le (S : Finset ℕ) (u v : ℕ → ℂ) :
    ‖∑ m ∈ S, u m * v m‖ ^ 2 ≤
      (∑ m ∈ S, ‖u m‖ ^ 2) * ∑ m ∈ S, ‖v m‖ ^ 2 := by
  have hn : ‖∑ m ∈ S, u m * v m‖ ≤ ∑ m ∈ S, ‖u m‖ * ‖v m‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun m => u m * v m)
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun m => ‖u m‖) (fun m => ‖v m‖))
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
def blockKernel (P D : Finset ℕ) (S : ℝ) (g : ℕ → ℂ) (q m : ℕ) : ℂ :=
  ∑ n ∈ P, ∑ r ∈ factorRange S,
    if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0
theorem convolution_subset_rectangle (Q R S : ℝ) (D : Finset ℕ)
    (hD : D ⊆ TwinH2.boxModuli Q) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) (E : ℕ → ℂ) :
    (∑ d ∈ D, (f*g) d * E d) =
      ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ D),
        (f t.1*g t.2) * E (t.1*t.2) := by
  calc
    _ = ∑ d ∈ D, (f*g) d * (if d ∈ D then E d else 0) := by
      apply sum_congr rfl
      intro d hd
      rw [if_pos hd]
    _ = ∑ d ∈ TwinH2.boxModuli Q, (f*g) d * (if d ∈ D then E d else 0) := by
      apply sum_subset hD
      intro d hd hnot
      simp only [if_neg hnot, mul_zero]
    _ = ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ TwinH2.boxModuli Q),
        (f t.1*g t.2) * (if t.1*t.2 ∈ D then E (t.1*t.2) else 0) :=
      convolution_rectangle Q R S hf hg _
    _ = _ := by
      rw [sum_filter, sum_filter]
      apply sum_congr rfl
      intro t ht
      by_cases h : t.1*t.2 ∈ D
      · simp only [h, if_true, hD h]
      · by_cases hh : t.1*t.2 ∈ TwinH2.boxModuli Q <;>
          simp only [h, if_false, hh, if_true, mul_zero]
theorem kernel_eq_sum_blocks (P D : Finset ℕ) (Q R S : ℝ)
    (hD : D ⊆ TwinH2.boxModuli Q) {f g : ArithmeticFunction ℂ}
    (hf : OrderOneAt R f) (hg : OrderOneAt S g) (m : ℕ) :
    kernel P D (fun d => (f*g) d) m =
      ∑ q ∈ factorRange R, f q * blockKernel P D S g q m := by
  unfold kernel blockKernel
  calc
    _ = ∑ n ∈ P, ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ D),
        (f t.1*g t.2) * (classDefect (t.1*t.2) 2 (m*n) : ℂ) := by
      apply sum_congr rfl
      intro n hn
      exact convolution_subset_rectangle Q R S D hD hf hg _
    _ = ∑ n ∈ P, ∑ q ∈ factorRange R, f q *
        ∑ r ∈ factorRange S, if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [sum_filter]
      unfold rectangle
      refine (sum_product' (factorRange R) (factorRange S)
        (fun q r => if q*r ∈ D then (f q*g r) *
          (classDefect (q*r) 2 (m*n) : ℂ) else 0)).trans ?_
      apply sum_congr rfl
      intro q hq
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      by_cases h : q*r ∈ D <;> simp [h, mul_assoc]
    _ = ∑ q ∈ factorRange R, ∑ n ∈ P, f q *
        ∑ r ∈ factorRange S, if q*r ∈ D then g r * (classDefect (q*r) 2 (m*n) : ℂ) else 0 := sum_comm
    _ = _ := by simp only [mul_sum]
theorem signed_error_eq_blocks {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(b+c)⌋₊ ≤ M)
    (Q R S : ℝ) (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    (∑ d ∈ D, (f*g) d * TwinH2.primeBoxDiscrepancy Y a b c d) =
      ∑ q ∈ factorRange R, f q *
        ∑ m ∈ Icc 1 M, primePairCoefficient (Y^b) (Y^c) m *
          blockKernel (TwinH2.boxPrimes (Y^a)) D S g q m := by
  rw [signed_error_eq_long_pair hY a b c M hM D (fun d => (f*g) d)]
  simp_rw [kernel_eq_sum_blocks _ _ Q R S hD hf hg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro m hm
  ring
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
theorem norm_sum_mul_sq_le_harmonic (T : Finset ℕ)
    (hT : ∀ q ∈ T, 0 < q) (u v : ℕ → ℂ) :
    ‖∑ q ∈ T, u q*v q‖^2 ≤
      (∑ q ∈ T, ‖u q‖^2/(q:ℝ)) * ∑ q ∈ T, (q:ℝ)*‖v q‖^2 := by
  let z : ℕ → ℂ := fun q => (Real.sqrt (q:ℝ) : ℂ)
  have hz (q : ℕ) : ‖z q‖^2 = (q:ℝ) := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg q)]
  have hzne (q : ℕ) (hq : q ∈ T) : z q ≠ 0 := by
    have hp : 0 < (q:ℝ) := by exact_mod_cast hT q hq
    change (Real.sqrt (q:ℝ) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  have hid : (∑ q ∈ T, (u q/z q)*(z q*v q)) = ∑ q ∈ T, u q*v q := by
    apply sum_congr rfl
    intro q hq
    rw [← mul_assoc, div_mul_cancel₀ _ (hzne q hq)]
  have hleft : (∑ q ∈ T, ‖u q/z q‖^2) = ∑ q ∈ T, ‖u q‖^2/(q:ℝ) := by
    apply sum_congr rfl
    intro q _
    rw [norm_div, div_pow, hz]
  have hright : (∑ q ∈ T, ‖z q*v q‖^2) = ∑ q ∈ T, (q:ℝ)*‖v q‖^2 := by
    apply sum_congr rfl
    intro q _
    rw [norm_mul, mul_pow, hz]
  have h := norm_sum_mul_sq_le T (fun q => u q/z q) (fun q => z q*v q)
  rwa [hid, hleft, hright] at h
theorem factorRange_harmonic_energy_le {R : ℝ} (hR : 1 ≤ R)
    {f : ArithmeticFunction ℂ} (hf : OrderOneAt R f) :
    (∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) ≤ 1+Real.log R := by
  have hfloor : 1 ≤ ⌊R⌋₊ := Nat.le_floor (by simpa using hR)
  have hfloorpos : (0:ℝ) < ⌊R⌋₊ := by exact_mod_cast (by omega : 0 < ⌊R⌋₊)
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊R⌋₊, 1/(q:ℝ) := by
      apply sum_le_sum
      intro q hq
      have h := hf.2 q
      have hn := norm_nonneg (f q)
      exact div_le_div_of_nonneg_right (by nlinarith : ‖f q‖^2 ≤ 1) (Nat.cast_nonneg _)
    _ ≤ 1+Real.log (⌊R⌋₊ : ℝ) :=
      BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log _
    _ ≤ 1+Real.log R := by
      linarith [Real.log_le_log hfloorpos (Nat.floor_le (show 0 ≤ R by linarith))]
end TwinH2.Linnik
end
end
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_eq_one {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    dyadicCutoff x = 1 := by
  apply dyadicBump.one_of_mem_closedBall
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_eq_one {M x : ℝ} (hM : 0 < M)
    (hx : x ∈ Icc M (2 * M)) : scaledDyadicCutoff M x = 1 := by
  apply dyadicCutoff_eq_one
  exact ⟨(le_div_iff₀ hM).mpr (by simpa using hx.1),
    (div_le_iff₀ hM).mpr hx.2⟩
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem primePairCoefficient_real_support {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {n : ℕ} (hn : primePairCoefficient u v n ≠ 0) :
    u*v < (n:ℝ) ∧ (n:ℝ) ≤ 4*u*v := by
  have hcard : (((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)).filter
      (fun t => t.1*t.2=n)).card ≠ 0 := by
    intro hh
    apply hn
    simp only [primePairCoefficient, hh, Nat.cast_zero]
  obtain ⟨t,ht⟩ := card_ne_zero.mp hcard
  obtain ⟨hts,htn⟩ := mem_filter.mp ht
  obtain ⟨ht1,ht2⟩ := mem_product.mp hts
  obtain ⟨hp1,hlo1,hhi1⟩ := mem_boxPrimes_data hu.le ht1
  obtain ⟨hp2,hlo2,hhi2⟩ := mem_boxPrimes_data hv.le ht2
  have he : (t.1:ℝ)*t.2 = n := by exact_mod_cast htn
  constructor
  · rw [← he]
    exact (mul_lt_mul_of_pos_right hlo1 hv).trans
      (mul_lt_mul_of_pos_left hlo2 (hu.trans hlo1))
  · rw [← he]
    calc
      _ ≤ (2*u)*(2*v) := mul_le_mul hhi1 hhi2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
def pairSmoothSupport (M : ℝ) : Finset ℕ :=
  dyadicCutoffNatSupport M ∪ dyadicCutoffNatSupport (2*M)
def pairSmoothWeight (M : ℝ) (m : ℕ) : ℝ :=
  scaledDyadicCutoff M m + scaledDyadicCutoff (2*M) m
theorem pairSmoothWeight_nonneg (M : ℝ) (m : ℕ) : 0 ≤ pairSmoothWeight M m :=
  add_nonneg (scaledDyadicCutoff_nonneg _ _) (scaledDyadicCutoff_nonneg _ _)
theorem pairSmoothWeight_covers {M : ℝ} (hM : 0 < M) {m : ℕ}
    (hlo : M ≤ (m:ℝ)) (hhi : (m:ℝ) ≤ 4*M) :
    m ∈ pairSmoothSupport M ∧ 1 ≤ pairSmoothWeight M m := by
  by_cases hm : (m:ℝ) ≤ 2*M
  · have he : scaledDyadicCutoff M m = 1 := scaledDyadicCutoff_eq_one hM ⟨hlo,hm⟩
    refine ⟨mem_union_left _ (scaledDyadicCutoff_mem_natSupport hM m (by rw [he]; norm_num)), ?_⟩
    unfold pairSmoothWeight
    rw [he]
    linarith [scaledDyadicCutoff_nonneg (2*M) (m:ℝ)]
  · have he : scaledDyadicCutoff (2*M) m = 1 :=
      scaledDyadicCutoff_eq_one (by positivity) ⟨by linarith,by linarith⟩
    refine ⟨mem_union_right _ (scaledDyadicCutoff_mem_natSupport (by positivity) m
      (by rw [he]; norm_num)), ?_⟩
    unfold pairSmoothWeight
    rw [he]
    linarith [scaledDyadicCutoff_nonneg M (m:ℝ)]
theorem norm_sum_mul_sq_le_supported_majorant (T U : Finset ℕ)
    (α K : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ m ∈ U, 0 ≤ w m)
    (hcover : ∀ m ∈ T, α m ≠ 0 → m ∈ U ∧ 1 ≤ w m) :
    ‖∑ m ∈ T, α m*K m‖^2 ≤
      (∑ m ∈ T, ‖α m‖^2) * (∑ m ∈ U, w m*‖K m‖^2) := by
  let V := T.filter (fun m => α m ≠ 0)
  have hVT : V ⊆ T := filter_subset _ _
  have hVU : V ⊆ U := fun m hm =>
    (hcover m (mem_filter.mp hm).1 (mem_filter.mp hm).2).1
  have he : (∑ m ∈ T, α m*K m) = ∑ m ∈ V, α m*K m := by
    symm
    apply sum_subset hVT
    intro m hm hnot
    have ha : α m = 0 := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hm,h⟩)
    rw [ha,zero_mul]
  rw [he]
  apply (norm_sum_mul_sq_le V α K).trans
  have hα : (∑ m ∈ V, ‖α m‖^2) ≤ ∑ m ∈ T, ‖α m‖^2 :=
    sum_le_sum_of_subset_of_nonneg hVT (fun _ _ _ => sq_nonneg _)
  have hK : (∑ m ∈ V, ‖K m‖^2) ≤ ∑ m ∈ U, w m*‖K m‖^2 := by
    calc
      _ ≤ ∑ m ∈ V, w m*‖K m‖^2 := by
        apply sum_le_sum
        intro m hm
        have hc := (hcover m (mem_filter.mp hm).1 (mem_filter.mp hm).2).2
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg ‖K m‖)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hVU
        (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))
  exact mul_le_mul hα hK (sum_nonneg (fun _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _))
def smoothWeightedBlockEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  ∑ q ∈ factorRange R, (q:ℝ) *
    ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m *
      ‖blockKernel P D S g q m‖^2
def pairSmoothBlockEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  smoothWeightedBlockEnergy P D R S g M +
    smoothWeightedBlockEnergy P D R S g (2*M)
theorem pairSmoothBlockEnergy_nonneg (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : 0 ≤ pairSmoothBlockEnergy P D R S g M := by
  unfold pairSmoothBlockEnergy smoothWeightedBlockEnergy
  exact add_nonneg
    (sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _) (sq_nonneg _)))))
    (sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _) (sq_nonneg _)))))
theorem pairSmooth_sum {M : ℝ} (hM : 0 < M) (F : ℕ → ℝ) :
    (∑ m ∈ pairSmoothSupport M, pairSmoothWeight M m*F m) =
      (∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*F m) +
      (∑ m ∈ dyadicCutoffNatSupport (2*M), scaledDyadicCutoff (2*M) m*F m) := by
  unfold pairSmoothWeight
  simp only [add_mul,sum_add_distrib]
  congr 1
  · symm
    apply sum_subset (subset_union_left : dyadicCutoffNatSupport M ⊆ pairSmoothSupport M)
    intro m hm hnot
    have hz : scaledDyadicCutoff M m = 0 := by
      by_contra h
      exact hnot (scaledDyadicCutoff_mem_natSupport hM m h)
    rw [hz,zero_mul]
  · symm
    apply sum_subset (subset_union_right : dyadicCutoffNatSupport (2*M) ⊆ pairSmoothSupport M)
    intro m hm hnot
    have hz : scaledDyadicCutoff (2*M) m = 0 := by
      by_contra h
      exact hnot (scaledDyadicCutoff_mem_natSupport (by positivity) m h)
    rw [hz,zero_mul]
theorem pairSmoothBlockEnergy_eq {M : ℝ} (hM : 0 < M)
    (P D : Finset ℕ) (R S : ℝ) (g : ℕ → ℂ) :
    pairSmoothBlockEnergy P D R S g M =
      ∑ q ∈ factorRange R, (q:ℝ)*
        ∑ m ∈ pairSmoothSupport M, pairSmoothWeight M m*‖blockKernel P D S g q m‖^2 := by
  unfold pairSmoothBlockEnergy smoothWeightedBlockEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [pairSmooth_sum hM]
  ring
theorem signed_error_sq_le_smooth_blocks {Y a b c : ℝ} (hY : 0 < Y)
    (hsum : a+b+c=1) (Q R S : ℝ) (hR : 1 ≤ R)
    (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖^2 ≤
      16*(1+Real.log R)*Y^(1-a)*
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) := by
  let M := ⌊4*Y^(b+c)⌋₊
  let β := primePairCoefficient (Y^b) (Y^c)
  let K := blockKernel (TwinH2.boxPrimes (Y^a)) D S g
  have hpair (q : ℕ) :
      ‖∑ m ∈ Icc 1 M, β m*K q m‖^2 ≤
        (∑ m ∈ Icc 1 M, ‖β m‖^2)*
          (∑ m ∈ pairSmoothSupport (Y^(b+c)), pairSmoothWeight (Y^(b+c)) m*‖K q m‖^2) := by
    apply norm_sum_mul_sq_le_supported_majorant _ _ _ _ _
      (fun m _ => pairSmoothWeight_nonneg _ m)
    intro m hm hβ
    have hbounds := primePairCoefficient_real_support (Real.rpow_pos_of_pos hY b)
      (Real.rpow_pos_of_pos hY c) hβ
    rw [← Real.rpow_add hY] at hbounds
    apply pairSmoothWeight_covers (Real.rpow_pos_of_pos hY _)
    · exact hbounds.1.le
    · simpa only [mul_assoc,Real.rpow_add hY] using hbounds.2
  rw [signed_error_eq_blocks hY a b c M le_rfl Q R S D hD hf hg]
  apply (norm_sum_mul_sq_le_harmonic _ (by
    intro q hq
    exact (mem_Icc.mp hq).1) _ _).trans
  have hb :
      (∑ q ∈ factorRange R, (q:ℝ)*‖∑ m ∈ Icc 1 M, β m*K q m‖^2) ≤
        (∑ m ∈ Icc 1 M, ‖β m‖^2) *
          pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) := by
    rw [pairSmoothBlockEnergy_eq (Real.rpow_pos_of_pos hY _),mul_sum]
    apply sum_le_sum
    intro q hq
    exact (mul_le_mul_of_nonneg_left (hpair q) (Nat.cast_nonneg q : (0:ℝ)≤q)).trans_eq (by ring)
  have hfn : 0 ≤ (∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) :=
    sum_nonneg (fun q _ => div_nonneg (sq_nonneg ‖f q‖) (Nat.cast_nonneg q))
  have hfirst := mul_le_mul_of_nonneg_left hb hfn
  apply hfirst.trans
  have hh := factorRange_harmonic_energy_le hR hf
  have hβ := long_prime_pair_energy hY hsum
  have hp := mul_le_mul hh hβ (sum_nonneg (fun _ _ => sq_nonneg _))
    (show 0 ≤ 1+Real.log R by linarith [Real.log_nonneg hR])
  calc
    _ = ((∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) *
        (∑ m ∈ Icc 1 M, ‖β m‖^2))*
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) := by ring
    _ ≤ ((1+Real.log R)*(16*Y^(1-a)))*
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) :=
      mul_le_mul_of_nonneg_right hp (pairSmoothBlockEnergy_nonneg _ _ _ _ _ _)
    _ = _ := by ring
end TwinH2.Linnik
end
end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro Y u a v R S hY hsum hR
  dsimp only
  intro f g hf hg
  let Q : ℝ := Y ^ (541 / 1000 : ℝ)
  exact TwinH2.Linnik.signed_error_sq_le_smooth_blocks (a := u) (b := a) (c := v)
    hY hsum Q R S hR (TwinH2.boxModuli Q) (fun _ hp => hp) hf hg
