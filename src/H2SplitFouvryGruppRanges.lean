import TwinH2FixedSplit

/-! Size hypotheses from Fouvry–Grupp, Lemma 5, (C.2) and (C.4), on the
enlarged H2 short-prime range. This module establishes range coverage only. -/

namespace TwinH2.Dispersion

/-- First three branches of the published Lemma 6, used only up to 1/4. -/
noncomputable def fgLevelOnFirstQuarter (v : ℝ) : ℝ :=
  if v ≤ 1 / 10 then 1 / 2 + v / 2
  else if v ≤ 1 / 6 then 13 / 24 + v / 12 else 1 / 2 + v / 3

theorem fg_level_margin {a b c v : ℝ} (hang : h2BoxAngles a b c)
    (hv : |v-a| ≤ 1/1000) :
    0 < v ∧ v < 1/4 ∧ 541/1000 + 3/1000 ≤ fgLevelOnFirstQuarter v := by
  obtain ⟨ha,hA,_⟩ := hang
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  refine ⟨by linarith, by linarith, ?_⟩
  unfold fgLevelOnFirstQuarter
  split_ifs <;> linarith

/-- Exact supports for a single factorization of each well-factorable weight. -/
theorem fg_factor_exponents (a : ℝ) :
    (544/1000 - a) + (a - 3/1000) = (541/1000 : ℝ) := by ring

def fgC2 (v r s eps : ℝ) : Prop :=
  eps ≤ v ∧ eps - 1 + 2*r + 2*s ≤ v ∧ v ≤ 5/6 - eps - 4*r/3 - 4*s/3

def fgC4 (v r s eps : ℝ) : Prop :=
  eps+s ≤ v ∧ v ≤ 1/2-r+s/2-eps ∧ v ≤ 2/5-2*r/5-eps ∧ v ≤ 1/2-3*r/4-eps

/-- The support bounds allow 0.001 for changes of dyadic scale on each axis.
All subrectangles satisfy one of the two published size conditions. -/
theorem fg_c2_or_c4_all_subrectangles {a b c v r s : ℝ} (hang : h2BoxAngles a b c)
    (hv : |v-a| ≤ 1/1000) (hr : r ≤ 545/1000-a) (hs : s ≤ a-2/1000) :
    fgC2 v r s (1/10000) ∨ fgC4 v r s (1/10000) := by
  obtain ⟨ha,hA,_⟩ := hang
  obtain ⟨hl,hu⟩ := abs_le.mp hv
  by_cases h : v ≤ 5/6 - 1/10000 - 4*r/3 - 4*s/3
  · left
    exact ⟨by linarith, by linarith, h⟩
  · right
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_level_margin
#print axioms TwinH2.Dispersion.fg_factor_exponents
#print axioms TwinH2.Dispersion.fg_c2_or_c4_all_subrectangles
