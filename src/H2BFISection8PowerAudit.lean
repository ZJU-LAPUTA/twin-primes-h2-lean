import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact exponent audit for the four explicit terms in the
reverse-completion bound for BFI (8.2). -/
set_option autoImplicit false
namespace TwinH2.BFISection8

theorem four_margins (v q r : ℝ) :
    let c := v+q
    let d := v
    let k := v-r
    let h := v+2*q+r-1
    let target := 2*v+3*q
    target-(c+d+k+h+q) = 1-2*v-q ∧
    target-(k+2*h+3*d/2+3*q) = 2-5*v/2-4*q-r ∧
    target-(k+2*h+c+d/2+q) = 2-5*v/2-3*q-r ∧
    target-(2*k+3*h+q) = 3-3*v-4*q-r := by
  dsimp only
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem uniform_rectangle_margins {v q r : ℝ} (hlo : 390/1000 ≤ v) (hhi : v ≤ 455/1000)
    (hq : q ≤ 542/1000-v) (hr : r ≤ v-1/1000) :
    3/1000 ≤ 1-2*v-q ∧ 28/1000 ≤ 2-5*v/2-4*q-r ∧
    1475/10000 ≤ 2-5*v/2-3*q-r ∧ 833/1000 ≤ 3-3*v-4*q-r := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem dispersion_normalization (v q r gap : ℝ) :
    (1-v)-3*q/2-r+(2*v+3*q-gap)/2 = 1-r-gap/2 := by ring

theorem positive_loss_budget {δ ν : ℝ} (hδ : δ ≤ 1/10000) (hν : ν ≤ 1/10000) :
    12/10000 ≤ (3/1000-3*δ-ν)/2-δ := by linarith

theorem direct_orientation_bad_box :
    let v := (4/10 : ℝ)
    let q := 542/1000-v
    let r := v-1/1000
    let h := v+2*q+r-1
    let k := v-r
    (2*v+3*q)-(k+2*h+2*q+3*(v+q)/2) = -(38/1000) := by
  dsimp only
  ring

#print axioms four_margins
#print axioms uniform_rectangle_margins
#print axioms dispersion_normalization
#print axioms positive_loss_budget
#print axioms direct_orientation_bad_box
end TwinH2.BFISection8
