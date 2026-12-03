import H2QFinish
import H2QPrimeDensity

/-! Exact normalization of the sieve total-mass main term using the proved uniform PNT. -/
open Real Filter Finset
open scoped Topology BigOperators
namespace TwinH2.BoxSum

theorem sieved_short_box_of_mass_bound {R : ℝ}
    (hM : ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      (9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c=1) →
      (((boxTriples Y a b c).filter (fun t => (tripleProduct t-2).Prime)).card : ℝ) ≤
        ((boxTriples Y a b c).card:ℝ)*
          ((4*(11011/16384:ℝ)/(73/128:ℝ)+1/10000)/log Y) + R*Y/(log Y)^6) :
    SievedShortBoxEstimate fixedBoxCoefficient R := by
  have hP := boxTriples_card_pnt_uniform
    (by norm_num : (0:ℝ)<9/100) (by norm_num : (0:ℝ)<1/10000)
  let K₀ : ℝ := 4*(11011/16384)/(73/128)
  have hK : 0 ≤ K₀+1/10000 := by norm_num [K₀]
  have hcoef : (1+(1/10000:ℝ))*(K₀+1/10000) ≤ fixedBoxCoefficient := by
    norm_num [K₀,fixedBoxCoefficient]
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
    field_simp [ht.ne',ha0.ne',hb0.ne',hc0.ne']
    <;> ring
  calc
    _ ≤ ((boxTriples Y a b c).card:ℝ)*((K₀+1/10000)/log Y) + R*Y/(log Y)^6 := hmain
    _ ≤ ((1+(1/10000:ℝ))*Y/((a*log Y)*(b*log Y)*(c*log Y))) *
        ((K₀+1/10000)/log Y) + R*Y/(log Y)^6 :=
      add_le_add (mul_le_mul_of_nonneg_right hmass (div_nonneg hK ht.le)) le_rfl
    _ = ((1+(1/10000:ℝ))*(K₀+1/10000))*Y /
        (log Y*(a*log Y)*(b*log Y)*(c*log Y)) + R*Y/(log Y)^6 := by rw [heq]
    _ ≤ _ := add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hY0.le) hden.le) le_rfl

end TwinH2.BoxSum

#print axioms TwinH2.BoxSum.sieved_short_box_of_mass_bound
