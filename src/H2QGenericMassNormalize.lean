import H2QQuarterBudget
import H2QPrimeDensity

/-! Uniform PNT normalization for any bounded nonnegative main coefficient.
The two fixed 1/10000 allowances fit inside an additive 1/1000. -/
open Real Filter Finset
open scoped Topology BigOperators

namespace TwinH2.BoxSum

theorem sieved_short_box_of_mass_bound_general {K₀ R : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₅ : K₀ ≤ 5)
    (hM : ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      (9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c=1) →
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t-2).Prime)).card : ℝ) ≤
        ((boxTriples Y a b c).card:ℝ)*((K₀+1/10000)/log Y) + R*Y/(log Y)^6) :
    SievedShortBoxEstimate (K₀+1/1000) R := by
  have hP := boxTriples_card_pnt_uniform
    (by norm_num : (0:ℝ)<9/100) (by norm_num : (0:ℝ)<1/10000)
  have hK : 0 ≤ K₀+1/10000 := by linarith
  have hcoef : (1+(1/10000:ℝ))*(K₀+1/10000) ≤ K₀+1/1000 := by nlinarith
  unfold SievedShortBoxEstimate
  filter_upwards [hM,hP,eventually_ge_atTop (2:ℝ)] with Y hMY hPY hY
  intro a b c ha ha' hb hc hsum
  have hmain := hMY a b c ⟨ha,ha',hb,hc,hsum⟩
  have hmass := hPY a b c ha (by linarith) (by linarith) hsum
  have hY0 : 0 < Y := by linarith
  have ht : 0 < log Y := Real.log_pos (by linarith)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hden : 0 < log Y*(a*log Y)*(b*log Y)*(c*log Y) := by positivity
  have heq : ((1+(1/10000:ℝ))*Y/((a*log Y)*(b*log Y)*(c*log Y))) *
      ((K₀+1/10000)/log Y) =
      ((1+(1/10000:ℝ))*(K₀+1/10000))*Y /
        (log Y*(a*log Y)*(b*log Y)*(c*log Y)) := by
    field_simp [ht.ne',ha0.ne',hb0.ne',hc0.ne'] <;> ring
  calc
    _ ≤ ((boxTriples Y a b c).card:ℝ)*((K₀+1/10000)/log Y) + R*Y/(log Y)^6 := hmain
    _ ≤ ((1+(1/10000:ℝ))*Y/((a*log Y)*(b*log Y)*(c*log Y))) *
        ((K₀+1/10000)/log Y) + R*Y/(log Y)^6 :=
      add_le_add (mul_le_mul_of_nonneg_right hmass (div_nonneg hK ht.le)) le_rfl
    _ = ((1+(1/10000:ℝ))*(K₀+1/10000))*Y /
        (log Y*(a*log Y)*(b*log Y)*(c*log Y)) + R*Y/(log Y)^6 := by rw [heq]
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hY0.le) hden.le) le_rfl

/-- A bounded sieve mass coefficient with a strict rational quarter margin suffices. -/
theorem h2_of_mass_bound_quarter_margin {K₀ R : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₅ : K₀ ≤ 5) (hR : 0 ≤ R)
    (hmargin : (K₀+1/1000)/2*(133/1280) < (1/4:ℝ))
    (hM : ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      (9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c=1) →
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t-2).Prime)).card : ℝ) ≤
        ((boxTriples Y a b c).card:ℝ)*((K₀+1/10000)/log Y) + R*Y/(log Y)^6) :
    OMA.R_TwinPrimes_twin_primes_R2.H2 :=
  h2_of_short_boxes_quarter_margin (by linarith) hR hmargin
    (sieved_short_box_of_mass_bound_general hK₀ hK₅ hM)

end TwinH2.BoxSum

#print axioms TwinH2.BoxSum.sieved_short_box_of_mass_bound_general
#print axioms TwinH2.BoxSum.h2_of_mass_bound_quarter_margin
