import H2LinnikModeSums

/-! On the full rotated modulus rectangle the only surviving carrier
condition on a product is the oddness of each of its factors. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace TwinH2.Linnik

theorem rotated_full_product_mem {Y u : ℝ} (hY : 0 < Y) {q n : ℕ}
    (hq : q ∈ Icc 1 ⌊Y^(u-1/1000)⌋₊) (hn : n ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊) :
    q*n ∈ boxModuli (Y^(541/1000 : ℝ)) ↔ q.Coprime 2 ∧ n.Coprime 2 := by
  obtain ⟨hq₀,hq₁⟩ := mem_Icc.mp hq
  obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
  have hprod : (q : ℝ)*n ≤ Y^(541/1000 : ℝ) := by
    calc
      _ ≤ Y^(u-1/1000)*Y^(542/1000-u) := mul_le_mul
        ((Nat.cast_le.mpr hq₁).trans (Nat.floor_le (Real.rpow_nonneg hY.le _)))
        ((Nat.cast_le.mpr hn₁).trans (Nat.floor_le (Real.rpow_nonneg hY.le _)))
        (Nat.cast_nonneg _) (Real.rpow_nonneg hY.le _)
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; ring
  have hbound : q*n ≤ ⌊Y^(541/1000 : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hprod)
  simp only [boxModuli,mem_filter,mem_Icc,Nat.coprime_mul_iff_left]
  exact ⟨fun h => h.2,fun h => ⟨⟨Nat.mul_pos hq₀ hn₀,hbound⟩,h⟩⟩

/-- In a repeated factor q*t*j, the full modulus condition places no
additional cutoff on j involving the outer factor q. -/
theorem rotated_full_triple_mem {Y u : ℝ} (hY : 0 < Y) {q t j : ℕ}
    (hq : q ∈ Icc 1 ⌊Y^(u-1/1000)⌋₊) (htj : t*j ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊) :
    q*t*j ∈ boxModuli (Y^(541/1000 : ℝ)) ↔
      q.Coprime 2 ∧ t.Coprime 2 ∧ j.Coprime 2 := by
  simpa only [Nat.mul_assoc,Nat.coprime_mul_iff_left] using rotated_full_product_mem hY hq htj

/-- Both original modulus guards in the squared operator separate into
the common-axis parity and the two inner-axis parities. -/
theorem rotated_full_pairSum_parity {Y u : ℝ} (hY : 0 < Y) (P : Finset ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    commonWeightedPairSum P (boxModuli (Y^(541/1000 : ℝ))) R S g keep F =
      ∑ q ∈ Icc 1 R, ∑ j ∈ Icc 1 S, ∑ b ∈ Icc 1 S,
        if q.Coprime 2 ∧ j.Coprime 2 ∧ b.Coprime 2 ∧ keep q j b then
          (q : ℂ)*(g j*star (g b))*((∑ n ∈ P, ∑ l ∈ P, F (q*j) (q*b) n l) : ℂ)
        else 0 := by
  dsimp only [commonWeightedPairSum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro b hb
  have he : q*j ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ q*b ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ keep q j b ↔
      q.Coprime 2 ∧ j.Coprime 2 ∧ b.Coprime 2 ∧ keep q j b := by
    rw [rotated_full_product_mem hY hq hj,rotated_full_product_mem hY hq hb]
    tauto
  by_cases h : q*j ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ q*b ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ keep q j b
  · simp only [if_pos h,if_pos (he.mp h)]
  · simp only [if_neg h,if_neg (fun hv => h (he.mpr hv))]

#print axioms rotated_full_triple_mem
#print axioms rotated_full_pairSum_parity

end TwinH2.Linnik
