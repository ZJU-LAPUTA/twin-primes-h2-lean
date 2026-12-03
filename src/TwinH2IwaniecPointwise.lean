import H2QErrorBudget

/-! A coarse pointwise majorant for the exact prime-box discrepancy.
This uses the already proved sixfold prime-factor multiplicity and total box
mass bound, and keeps the exact coprime main term. -/

open Real

namespace TwinH2.Iwaniec

/-- Every positive modulus at most Y has the uniform totient majorant.
No separation of the prime boxes or squarefree hypothesis is required. -/
theorem primeBoxDiscrepancy_le_62_mass {Y a b c : ℝ} {d : ℕ}
    (hY : 1 ≤ Y) (hsum : a + b + c = 1) (hd : 0 < d)
    (hdY : (d : ℝ) ≤ Y) :
    ‖primeBoxDiscrepancy Y a b c d‖ ≤ 62 * Y / (d.totient : ℝ) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ0 : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hφd : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hmass : ((boxTriples Y a b c).card : ℝ) / d.totient ≤
      8 * Y / d.totient :=
    div_le_div_of_nonneg_right (boxTriples_card_le_eight hY0 hsum) hφ0.le
  have hone : (1 : ℝ) ≤ Y / d := (le_div_iff₀ hd0).mpr (by simpa using hdY)
  have hdiv : Y / (d : ℝ) ≤ Y / d.totient :=
    div_le_div_of_nonneg_left hY0.le hφ0 hφd
  calc
    _ ≤ 6 * (8 * Y / (d : ℝ) + 1) + 8 * Y / d.totient :=
      (primeBoxDiscrepancy_at_scale hY0 hsum hd).trans (add_le_add le_rfl hmass)
    _ ≤ 6 * (8 * Y / (d : ℝ) + Y / d) + 8 * Y / d.totient :=
      add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hone) (by norm_num : (0 : ℝ) ≤ 6)) le_rfl
    _ = 54 * (Y / (d : ℝ)) + 8 * (Y / d.totient) := by ring
    _ ≤ 54 * (Y / d.totient) + 8 * (Y / d.totient) :=
      add_le_add (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 54)) le_rfl
    _ = _ := by ring

end TwinH2.Iwaniec

#print axioms TwinH2.Iwaniec.primeBoxDiscrepancy_le_62_mass
