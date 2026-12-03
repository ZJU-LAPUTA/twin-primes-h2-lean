import H2SplitFouvryGruppRotatedInputs

/-! In the rotated H2 boxes the short prime is larger than every individual
modulus factor, including the upper ends of the dyadic cells. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.PrimeConditions
namespace TwinH2.Dispersion

/-- Both modulus axes lie below every designated prime, including the factor
two at the end of a dyadic interval. The threshold precedes all box angles. -/
theorem fg_rotated_moduli_below_prime :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ n ∈ boxPrimes (Y^u), ∀ k : ℕ, 0 < k →
        ((k:ℝ) ≤ 2*Y^(542/1000-u) ∨ (k:ℝ) ≤ 2*Y^(u-1/1000)) →
        k < n ∧ n.Coprime k := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with Y hgap hY
  intro a b c hang
  let u := min b c
  have hu : 39/100 ≤ u := (fg_min_long_data hang).1
  have hY0 := zero_lt_one.trans_le hY
  have hsmall : Y^(542/1000-u) ≤ Y^(u-1/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hsep : 2*Y^(u-1/1000) ≤ Y^u := by
    calc
      _ ≤ Y^(1/1000:ℝ)*Y^(u-1/1000) :=
        mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hY0.le _)
      _ = _ := by rw [← Real.rpow_add hY0]; congr 1; ring
  dsimp only
  intro n hn k hk hsize
  obtain ⟨hnp,hnlo,_⟩ := mem_boxPrimes_data (Real.rpow_nonneg hY0.le _) hn
  have hkn : k < n := by
    have hkr : (k:ℝ) ≤ 2*Y^(u-1/1000) := hsize.elim
      (fun hs => hs.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))) id
    exact_mod_cast lt_of_le_of_lt (hkr.trans hsep) hnlo
  exact ⟨hkn,hnp.coprime_iff_not_dvd.mpr (fun h => hkn.not_ge (Nat.le_of_dvd hk h))⟩

/-- Positive arbitrary small integer factors, including composites, have
unique representations n*q on the real short-prime carrier. -/
theorem fg_rotated_prime_modulus_injective :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ U : Finset ℕ, (∀ q ∈ U, 0 < q ∧ (q:ℝ) ≤ 2*Y^(542/1000-u)) →
        Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) ((boxPrimes (Y^u)).product U) := by
  filter_upwards [fg_rotated_moduli_below_prime,eventually_ge_atTop (1:ℝ)] with Y hsep hY
  intro a b c hang
  dsimp only
  intro U hU x hx y hy he
  change x.1*x.2=y.1*y.2 at he
  obtain ⟨hxn,hxq⟩ := mem_product.mp hx
  obtain ⟨hyn,hyq⟩ := mem_product.mp hy
  have hp := (mem_boxPrimes_data (Real.rpow_nonneg (zero_le_one.trans hY) _) hxn).1
  have hp' := (mem_boxPrimes_data (Real.rpow_nonneg (zero_le_one.trans hY) _) hyn).1
  have hd : x.1 ∣ y.1*y.2 := by rw [← he]; exact dvd_mul_right _ _
  have hxy : x.1=y.1 := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp h
    · have hc := (hsep a b c hang x.1 hxn y.2 (hU _ hyq).1 (Or.inl (hU _ hyq).2)).2
      exact (hp.coprime_iff_not_dvd.mp hc h).elim
  apply Prod.ext hxy
  rw [← hxy] at he
  exact Nat.eq_of_mul_eq_mul_left hp.pos he

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_rotated_moduli_below_prime
#print axioms TwinH2.Dispersion.fg_rotated_prime_modulus_injective
