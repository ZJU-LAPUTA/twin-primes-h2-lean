import H2PCharacter
import TwinH2Shells

/-! Uniform transfer of prime character SW from T to the variable scale T=Y^c.
The implied constant and threshold precede the exponent c and all endpoints. -/

open Filter Finset
open scoped BigOperators

namespace TwinH2.PrimeConditions

theorem log_power_conductor_transfer {L m B : ℝ} (hL : 9 ≤ L)
    (hm : L ≤ 3*m) (hB : 0 ≤ B) :
    L^B ≤ m^(2*B) := by
  have hL0 : 0 ≤ L := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hm3 : 3 ≤ m := by linarith
  have hprod := mul_le_mul_of_nonneg_right hm3 hm0
  have hsq : L ≤ m^2 := by nlinarith
  calc
    _ ≤ (m^2)^B := Real.rpow_le_rpow hL0 hsq hB
    _ = _ := by rw [Real.rpow_mul hm0, Real.rpow_two]

/-- All exponents c≥39/100 and all subintervals share one constant and threshold. -/
theorem prime_character_siegelWalfisz_power_scale {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ c : ℝ, (39/100 : ℝ) ≤ c →
      ∀ u v : ℝ, Y^c ≤ u → u ≤ v → v ≤ 2*Y^c →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log Y)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ shortPrimeInterval u v, χ (p : ZMod q)‖ ≤
        C*Y^c/(Real.log Y)^A := by
  obtain ⟨C,hC,he⟩ := prime_character_siegelWalfisz A (2*B)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp he
  have hη : 0 < (39/100 : ℝ) := by norm_num
  have hpη : 0 < (39/100 : ℝ)^A := Real.rpow_pos_of_pos hη _
  refine ⟨C/(39/100 : ℝ)^A, div_pos hC hpη, ?_⟩
  have ht := (tendsto_rpow_atTop hη).eventually_ge_atTop T₀
  filter_upwards [ht, Real.tendsto_log_atTop.eventually_ge_atTop 9,
    eventually_ge_atTop (3:ℝ)] with Y hYscale hlogY hY3
  intro c hc u v hTu huv hvT q hq hqB χ hχ
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hL0 : 0 < Real.log Y := by linarith
  have hc0 : 0 < c := hη.trans_le hc
  have hTpos : 0 < Y^c := Real.rpow_pos_of_pos hY0 _
  have hTlarge : T₀ ≤ Y^c :=
    hYscale.trans (Real.rpow_le_rpow_of_exponent_le hY1 hc)
  have hlogT : Real.log (Y^c) = c*Real.log Y := Real.log_rpow hY0 c
  have hlogTpos : 0 < Real.log (Y^c) := by rw [hlogT]; positivity
  have hthree : Real.log Y ≤ 3*Real.log (Y^c) := by
    rw [hlogT]
    have hm := mul_le_mul_of_nonneg_right hc hL0.le
    nlinarith
  have hqT : (q : ℝ) ≤ (Real.log (Y^c))^(2*B) :=
    hqB.trans (log_power_conductor_transfer hlogY hthree hB)
  have he' := hT₀ (Y^c) hTlarge u v hTu huv hvT q hq hqT χ hχ
  have hpower : (39/100 : ℝ)^A * (Real.log Y)^A ≤
      (Real.log (Y^c))^A := by
    rw [← Real.mul_rpow hη.le hL0.le, hlogT]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hc hL0.le) hA
  have hden : 0 < (39/100 : ℝ)^A * (Real.log Y)^A := by positivity
  calc
    _ ≤ C*Y^c/(Real.log (Y^c))^A := he'
    _ ≤ C*Y^c/((39/100 : ℝ)^A * (Real.log Y)^A) :=
      div_le_div_of_nonneg_left (by positivity) hden hpower
    _ = _ := by ring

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

/-- The literal boxPrimes interface needed by the convolution distribution proof. -/
theorem boxPrime_character_siegelWalfisz {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ c : ℝ, (39/100 : ℝ) ≤ c →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log Y)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ TwinH2.boxPrimes (Y^c), χ (p : ZMod q)‖ ≤
        C*Y^c/(Real.log Y)^A := by
  obtain ⟨C,hC,he⟩ := prime_character_siegelWalfisz_power_scale hA hB
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with Y hY hY3
  intro c hc q hq hqB χ hχ
  have hY0 : 0 ≤ Y := by linarith
  rw [boxPrimes_eq_shortPrimeInterval (Real.rpow_nonneg hY0 _)]
  exact hY c hc (Y^c) (2*Y^c) le_rfl
    (by nlinarith [Real.rpow_nonneg hY0 c]) le_rfl q hq hqB χ hχ

#print axioms prime_character_siegelWalfisz_power_scale
#print axioms boxPrime_character_siegelWalfisz
#check boxPrime_character_siegelWalfisz

end TwinH2.PrimeConditions
