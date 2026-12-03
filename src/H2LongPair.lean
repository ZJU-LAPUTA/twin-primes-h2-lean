import H2PPair

/-! # The actual long two-prime coefficient in Linnik dispersion

The two long prime boxes may overlap. Their product coefficient is therefore
not asserted to be at most one: its exact ordered multiplicity is at most two.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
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

/-- No disjointness of the long boxes is needed for this energy estimate. -/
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

/-- The full long coefficient energy is O(Y^(1-a)), uniformly over boxes. -/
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

#print axioms primePairCoefficient_norm_le_two
#print axioms primePairCoefficient_energy_le
#print axioms long_prime_pair_energy

end TwinH2.PrimeConditions
