import H2SplitBFIPhysicalGcd

/-! The finite square with the actual positive prime, dyadic modulus and
integer gcd scales used by the unrounded smooth Poisson sums. -/

noncomputable section
open Real Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8

/-- Q is an upper bound for every small factor in the cell, R is the
lower endpoint for the common factor, and t is the actual positive gcd.
The same height may be used for smoothing at M and 2M. -/
theorem rotated_cell_energy (A₀ : ℤ) (hA₀ : A₀ ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, Dispersion.h2BoxAngles a b c →
      let u := min b c
      let N := Y^u
      let M := Y^(1-u)
      ∀ Q R : ℝ, 1 ≤ Q → Q ≤ 2*Y^(542/1000-u) → 1 ≤ R → R ≤ 2*Y^(u-1/1000) →
      ∀ t : ℕ, 0<t → (t:ℝ)≤Q → ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) →
        energy A₀ ⌊4*N*(Q/t)⌋₊ ⌊2*N⌋₊ ⌊N/(R*t)⌋₊
          ⌊Y^(1/100000:ℝ)*Q^2*R/(M*t)⌋₊ ⌊2*(Q/t)⌋₊ α ≤
          A*(N^2*(Q/t)^3)/Y^(266/100000:ℝ) := by
  obtain ⟨A,hA,hE⟩ := energy_rounded_after_gcd A₀ hA₀
  refine ⟨A,hA,?_⟩
  filter_upwards [hE,eventually_ge_atTop (2:ℝ)] with Y he hY
  intro a b c hang
  let u := min b c
  let N := Y^u
  let M := Y^(1-u)
  dsimp only
  intro Q R hQ hQ' hR hR' t ht htQ α hα
  have hY1 : 1<Y := by linarith
  have hy := zero_lt_one.trans hY1
  have hL := log_pos hY1
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have hN : 0<N := rpow_pos_of_pos hy u
  let q := log Q/log Y
  let r := log R/log Y
  let τ := log (t:ℝ)/log Y
  let q' := q-τ
  let r' := r+τ
  have hτ : 0≤τ := div_nonneg (log_nonneg (by exact_mod_cast ht)) hL.le
  have hτq : τ≤q := div_le_div_of_nonneg_right (log_le_log ht' htQ) hL.le
  have vId : log N/log Y=u := by
    dsimp [N]
    rw [log_rpow hy]
    field_simp
  have hp (x : ℝ) (hx : 0<x) : Y^(log x/log Y)=x := by
    rw [rpow_def_of_pos hy,show log Y*(log x/log Y)=log x by field_simp,exp_log hx]
  have hq : Y^q'=Q/t := by
    dsimp only [q',q,τ]
    rw [rpow_sub hy,hp _ hQ0,hp _ ht']
  have hr : Y^r'=R*t := by
    dsimp only [r',r,τ]
    rw [rpow_add hy,hp _ hR0,hp _ ht']
  have hb := he a b c hang Y N Q R le_rfl (by linarith) le_rfl (by linarith only [hN])
    hQ hQ' hR hR' τ hτ hτq α hα
  change physicalEnergy A₀ (log N/log Y) q' r' Y α ≤ A*Y^(2*(log N/log Y)+3*q'-266/100000) at hb
  rw [vId] at hb
  have cId : 4*Y^(u+q')=4*N*(Q/t) := by rw [rpow_add hy,hq]; ring
  have kId : Y^(u-r')=N/(R*t) := by rw [rpow_sub hy,hr]
  have hId : Y^(u+2*q'+r'-1+1/100000)=Y^(1/100000:ℝ)*Q^2*R/(M*t) := by
    rw [show u+2*q'+r'-1+1/100000=1/100000+q'+q'+r'-(1-u) by ring,
      rpow_sub hy,rpow_add hy,rpow_add hy,rpow_add hy,hq,hr]
    dsimp only [M]
    field_simp
  have boundId : Y^(2*u+3*q'-266/100000)=N^2*(Q/t)^3/Y^(266/100000:ℝ) := by
    rw [show 2*u+3*q'-266/100000=u+u+q'+q'+q'-266/100000 by ring,
      rpow_sub hy,rpow_add hy,rpow_add hy,rpow_add hy,rpow_add hy,hq]
    dsimp only [N]
    ring
  unfold physicalEnergy at hb
  rw [cId,kId,hId,hq,boundId] at hb
  exact hb.trans_eq (by ring)

end TwinH2.BFISection8

#print axioms TwinH2.BFISection8.rotated_cell_energy
