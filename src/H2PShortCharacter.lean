import H2PSmallSW
import H2PCharacter

/-! The short-prime character SW bound, uniform in the power-box exponent,
the auxiliary coprimality mask, and every polylogarithmic modulus. -/

open Filter Finset Real
open scoped BigOperators

namespace TwinH2.PrimeConditions

theorem boxPrime_character_siegelWalfisz_short_scale {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ a : ℝ, (9/100:ℝ) ≤ a →
      ∀ q d : ℕ, 0 < q → 0 < d → (q : ℝ) ≤ (log Y)^B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖∑ p ∈ (TwinH2.boxPrimes (Y^a)).filter (fun p => p.Coprime d),
          χ (p : ZMod q)‖ ≤
        C*Y^a*(d.divisors.card:ℝ)/(log Y)^A := by
  obtain ⟨C,hC,he⟩ := boxPrime_siegelWalfisz_short_scale (add_nonneg hA hB)
  refine ⟨C,hC,?_⟩
  filter_upwards [he,eventually_ge_atTop (3:ℝ)] with Y hY hY3
  intro a ha q d hq hd hqB χ hχ
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < log Y := Real.log_pos (by linarith)
  have hAp : 0 < (log Y)^A := Real.rpow_pos_of_pos hlog _
  have hBp : 0 < (log Y)^B := Real.rpow_pos_of_pos hlog _
  have hK : 0 ≤ C*Y^a*(d.divisors.card:ℝ)/(log Y)^(A+B) := by positivity
  calc
    _ ≤ (q:ℝ)*(C*Y^a*(d.divisors.card:ℝ)/(log Y)^(A+B)) :=
      character_norm_le_residue_bound _ hq χ hχ hK
        (fun r hr => hY a ha q d hq hd r hr)
    _ ≤ (log Y)^B*(C*Y^a*(d.divisors.card:ℝ)/(log Y)^(A+B)) :=
      mul_le_mul_of_nonneg_right hqB hK
    _ = _ := by
      rw [Real.rpow_add hlog]
      field_simp

#print axioms boxPrime_character_siegelWalfisz_short_scale

end TwinH2.PrimeConditions
