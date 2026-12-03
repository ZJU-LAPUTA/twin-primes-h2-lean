import H2PScale

/-! Exact finite coefficients for the product of the two smaller prime boxes.
Multiplicity is retained by definition, then proved at most one when the prime
intervals are disjoint. No distribution estimate is assumed in this file. -/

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

theorem prime_pair_product_injective {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hsep : 2*u ≤ v) :
    Set.InjOn (fun t : ℕ×ℕ => t.1*t.2)
      ((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)) := by
  intro t ht w hw he
  change t.1*t.2=w.1*w.2 at he
  obtain ⟨ht1,ht2⟩ := mem_product.mp ht
  obtain ⟨hw1,hw2⟩ := mem_product.mp hw
  obtain ⟨hp1,hp1lo,hp1hi⟩ := mem_boxPrimes_data hu ht1
  obtain ⟨hp2,hp2lo,hp2hi⟩ := mem_boxPrimes_data hv ht2
  obtain ⟨hq1,hq1lo,hq1hi⟩ := mem_boxPrimes_data hu hw1
  obtain ⟨hq2,hq2lo,hq2hi⟩ := mem_boxPrimes_data hv hw2
  have hd : t.1 ∣ w.1*w.2 := by rw [← he]; exact dvd_mul_right _ _
  have he1 : t.1=w.1 := by
    rcases hp1.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp1 hq1).mp h
    · have heq := (Nat.prime_dvd_prime_iff_eq hp1 hq2).mp h
      have her : (t.1:ℝ)=(w.2:ℝ) := by exact_mod_cast heq
      linarith
  have he2 : t.2=w.2 := by
    rw [← he1] at he
    exact Nat.eq_of_mul_eq_mul_left hp1.pos he
  exact Prod.ext he1 he2

theorem primePairCoefficient_norm_le_one {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsep : 2*u ≤ v) (n : ℕ) :
    ‖primePairCoefficient u v n‖ ≤ 1 := by
  classical
  have hi := prime_pair_product_injective hu hv hsep
  have hcard :
      (((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)).filter
        (fun t => t.1*t.2=n)).card ≤ 1 := by
    apply card_le_one.mpr
    intro t ht w hw
    obtain ⟨hts,htn⟩ := mem_filter.mp ht
    obtain ⟨hws,hwn⟩ := mem_filter.mp hw
    exact hi hts hws (htn.trans hwn.symm)
  simp only [primePairCoefficient,Complex.norm_natCast]
  exact_mod_cast hcard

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

theorem primePairCoefficient_support {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    {n : ℕ} (hn : primePairCoefficient u v n ≠ 0) :
    n ∈ Icc 1 ⌊4*u*v⌋₊ := by
  classical
  have hcard : (((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)).filter
      (fun t => t.1*t.2=n)).card ≠ 0 := by
    intro hh
    apply hn
    simp only [primePairCoefficient,hh,Nat.cast_zero]
  obtain ⟨t,ht⟩ := card_ne_zero.mp hcard
  obtain ⟨hts,htn⟩ := mem_filter.mp ht
  simpa only [htn] using prime_pair_product_mem_range hu hv hts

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

/-- Every value-weighted sum is exactly the original pair sum. -/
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

/-- Separation of the two smaller boxes is uniform over the angle parameters. -/
theorem prime_pair_box_separation :
    ∀ᶠ Y : ℝ in atTop, ∀ a b : ℝ,
      a ≤ (21/100:ℝ) → (39/100:ℝ) ≤ b → 2*Y^a ≤ Y^b := by
  have hδ : 0 < (18/100:ℝ) := by norm_num
  filter_upwards [(tendsto_rpow_atTop hδ).eventually_ge_atTop 2,
    eventually_ge_atTop (2:ℝ)] with Y hYδ hY2
  intro a b ha hb
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  calc
    _ ≤ 2*Y^(21/100:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY1 ha) (by norm_num)
    _ ≤ Y^(18/100:ℝ)*Y^(21/100:ℝ) :=
      mul_le_mul_of_nonneg_right hYδ (Real.rpow_nonneg hY0.le _)
    _ = Y^(39/100:ℝ) := by rw [← Real.rpow_add hY0]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 hb

theorem primePairCoefficient_norm_uniform :
    ∀ᶠ Y : ℝ in atTop, ∀ a b : ℝ,
      a ≤ (21/100:ℝ) → (39/100:ℝ) ≤ b → ∀ n : ℕ,
      ‖primePairCoefficient (Y^a) (Y^b) n‖ ≤ 1 := by
  filter_upwards [prime_pair_box_separation,eventually_ge_atTop (2:ℝ)] with Y hY hY2
  intro a b ha hb n
  exact primePairCoefficient_norm_le_one
    (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    (hY a b ha hb) n

#print axioms primePairCoefficient_norm_uniform
#print axioms primePairCoefficient_sum
#print axioms primePairCoefficient_support

end TwinH2.PrimeConditions
