import H2PScale

/-! The short-variable SW prerequisite of the Iwaniec--Pomykała route.
A positive lower exponent is arbitrary, so this covers p1 of size Y^a
with a >= 9/100 as well as the longer prime used in ordinary BV. -/

open Filter Finset
open scoped BigOperators Classical

namespace TwinH2.PrimeConditions

/-- Uniform progression SW on arbitrary subintervals of a varying power box,
with the auxiliary coprimality integer quantified after the common threshold. -/
theorem prime_interval_siegelWalfisz_power_scale {A eta : ℝ}
    (hA : 0 ≤ A) (heta : 0 < eta) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a : ℝ, eta ≤ a →
      ∀ u v : ℝ, Y^a ≤ u → u ≤ v → v ≤ 2*Y^a →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (shortPrimeInterval u v).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤
        C*Y^a*(d.divisors.card:ℝ)/(Real.log Y)^A := by
  obtain ⟨C,hC,he⟩ := prime_interval_siegelWalfisz_complex A
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp he
  have hpeta : 0 < eta^A := Real.rpow_pos_of_pos heta _
  refine ⟨C/eta^A,div_pos hC hpeta,?_⟩
  have ht := (tendsto_rpow_atTop heta).eventually_ge_atTop T₀
  filter_upwards [ht,eventually_ge_atTop (3:ℝ)] with Y hscale hY3
  intro a ha u v hTu huv hvT q d hq hd r hr
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hL0 : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlarge : T₀ ≤ Y^a :=
    hscale.trans (Real.rpow_le_rpow_of_exponent_le hY1 ha)
  have hlog : Real.log (Y^a) = a*Real.log Y := Real.log_rpow hY0 a
  have hpow : eta^A*(Real.log Y)^A ≤ (Real.log (Y^a))^A := by
    rw [← Real.mul_rpow heta.le hL0.le,hlog]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right ha hL0.le) hA
  have hden : 0 < eta^A*(Real.log Y)^A := by positivity
  calc
    _ ≤ C*Y^a*(d.divisors.card:ℝ)/(Real.log (Y^a))^A :=
      hT₀ (Y^a) hlarge u v hTu huv hvT q d hq hd r hr
    _ ≤ C*Y^a*(d.divisors.card:ℝ)/(eta^A*(Real.log Y)^A) :=
      div_le_div_of_nonneg_left (by positivity) hden hpow
    _ = _ := by ring

/-- The literal short-prime coefficient, including the auxiliary mask. -/
theorem boxPrime_siegelWalfisz_short_scale {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a : ℝ, (9/100:ℝ) ≤ a →
      ∀ q d : ℕ, 0 < q → 0 < d → ∀ r : ℕ, r.Coprime q →
      ‖∑ p ∈ (TwinH2.boxPrimes (Y^a)).filter (fun p => p.Coprime d),
          (classDefect q r p : ℂ)‖ ≤
        C*Y^a*(d.divisors.card:ℝ)/(Real.log Y)^A := by
  obtain ⟨C,hC,he⟩ := prime_interval_siegelWalfisz_power_scale
    hA (by norm_num : (0:ℝ)<9/100)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with Y hY hY3
  intro a ha q d hq hd r hr
  have hY0 : 0 ≤ Y := by linarith
  rw [boxPrimes_eq_shortPrimeInterval (Real.rpow_nonneg hY0 _)]
  exact hY a ha (Y^a) (2*Y^a) le_rfl
    (by nlinarith [Real.rpow_nonneg hY0 a]) le_rfl q d hq hd r hr

#print axioms prime_interval_siegelWalfisz_power_scale
#print axioms boxPrime_siegelWalfisz_short_scale

end TwinH2.PrimeConditions
