import TwinH2Shells
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabPNT

/-! The actual prime number theorem supplies a single threshold for every balanced
ordered prime box. This is a main-term bound, independent of the distribution hypothesis. -/

open Real Filter Finset LiLiuPrereqBuchstab
open scoped Topology BigOperators

namespace TwinH2

theorem boxPrimes_card_eq_primePi {u : ℝ} (hu : 0 ≤ u) :
    ((boxPrimes u).card : ℝ) = primePi (2*u) - primePi u := by
  classical
  let S := Nat.primesLE ⌊2*u⌋₊
  let T := Nat.primesLE ⌊u⌋₊
  have hu2 : 0 ≤ 2*u := by positivity
  have hS (p : ℕ) : p ∈ S ↔ p.Prime ∧ (p:ℝ) ≤ 2*u := by
    simp only [S,Nat.mem_primesLE,Nat.le_floor_iff hu2]
    tauto
  have hT (p : ℕ) : p ∈ T ↔ p.Prime ∧ (p:ℝ) ≤ u := by
    simp only [T,Nat.mem_primesLE,Nat.le_floor_iff hu]
    tauto
  have hB (p : ℕ) : p ∈ boxPrimes u ↔ p.Prime ∧ u < (p:ℝ) ∧ (p:ℝ) ≤ 2*u := by
    simp only [boxPrimes,Finset.mem_filter,Finset.mem_Icc,Nat.le_floor_iff hu2]
    constructor
    · intro h
      exact ⟨h.2.2,h.2.1,h.1.2⟩
    · rintro ⟨hp,hlo,hhi⟩
      exact ⟨⟨hp.pos,hhi⟩,hlo,hp⟩
  have hsub : T ⊆ S := by
    intro p hp
    obtain ⟨hp,hpu⟩ := (hT p).mp hp
    exact (hS p).mpr ⟨hp,hpu.trans (by linarith)⟩
  have heq : boxPrimes u = S \ T := by
    ext p
    rw [Finset.mem_sdiff,hS,hT,hB]
    constructor
    · intro hp
      exact ⟨⟨hp.1,hp.2.2⟩,fun hh => (not_le_of_gt hp.2.1) hh.2⟩
    · rintro ⟨⟨hp,hp2⟩,hh⟩
      exact ⟨hp,lt_of_not_ge (fun hpu => hh ⟨hp,hpu⟩),hp2⟩
  rw [heq,Finset.card_sdiff,Finset.inter_eq_left.mpr hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]
  simp only [S,T,primePi,Nat.primesLE_card_eq_primeCounting]

/-- The factor is 1+ε for the dyadic interval, with its exact open lower endpoint. -/
theorem boxPrimes_card_pnt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ((boxPrimes u).card : ℝ) ≤ (1+ε)*u/log u := by
  have hδ : 0 < ε/3 := by positivity
  have he := tendsto_primeErrorEnvelope.eventually (gt_mem_nhds hδ)
  filter_upwards [he,eventually_ge_atTop primeErrorStart,
    eventually_gt_atTop (1:ℝ)] with u henv hstart hu
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hlog : 0 < log u := Real.log_pos hu
  have hu2 : u ≤ 2*u := by linarith
  have h2u : 1 < 2*u := by linarith
  have hlog2 : 0 < log (2*u) := Real.log_pos h2u
  have hm0 : 0 ≤ u/log u := (div_pos hu0 hlog).le
  have hm2 : 0 ≤ (2*u)/log (2*u) := by positivity
  have he1 := primePi_error_le hstart (le_refl u)
  have he2 := primePi_error_le hstart hu2
  have hupper : primePi (2*u) ≤ (1+ε/3)*((2*u)/log (2*u)) := by
    have hh := (abs_le.mp he2).2
    have hb := mul_le_mul_of_nonneg_right henv.le hm2
    nlinarith
  have hlower : (1-ε/3)*(u/log u) ≤ primePi u := by
    have hh := (abs_le.mp he1).1
    have hb := mul_le_mul_of_nonneg_right henv.le hm0
    nlinarith
  have hd : (2*u)/log (2*u) ≤ (2*u)/log u :=
    div_le_div_of_nonneg_left (by positivity) hlog (Real.log_le_log hu0 hu2)
  rw [boxPrimes_card_eq_primePi hu0.le]
  calc
    _ ≤ (1+ε/3)*((2*u)/log (2*u)) - (1-ε/3)*(u/log u) := sub_le_sub hupper hlower
    _ ≤ (1+ε/3)*((2*u)/log u) - (1-ε/3)*(u/log u) := by
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left hd (by positivity)) _
    _ = _ := by ring

/-- The PNT threshold is fixed before the three exponents are quantified. -/
theorem boxTriples_card_pnt_uniform {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      η ≤ a → η ≤ b → η ≤ c → a+b+c=1 →
      ((boxTriples Y a b c).card : ℝ) ≤
        (1+ε)*Y/((a*log Y)*(b*log Y)*(c*log Y)) := by
  let δ : ℝ := min 1 (ε/7)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε/7 := min_le_right _ _
  have hcube : (1+δ)^3 ≤ 1+ε := by
    have hsq : δ^2 ≤ δ := by nlinarith
    have hcb : δ^3 ≤ δ^2 := by
      nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hδ1)]
    nlinarith
  obtain ⟨U,hU⟩ := eventually_atTop.mp (boxPrimes_card_pnt hδ)
  have hp := (tendsto_rpow_atTop hη).eventually_ge_atTop U
  filter_upwards [hp,eventually_ge_atTop (2:ℝ)] with Y hYU hY
  intro a b c ha hb hc hsum
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have ht : 0 < log Y := Real.log_pos (by linarith)
  have ha0 : 0 < a := hη.trans_le ha
  have hb0 : 0 < b := hη.trans_le hb
  have hc0 : 0 < c := hη.trans_le hc
  have hpa := hU (Y^a) (hYU.trans (Real.rpow_le_rpow_of_exponent_le hY1 ha))
  have hpb := hU (Y^b) (hYU.trans (Real.rpow_le_rpow_of_exponent_le hY1 hb))
  have hpc := hU (Y^c) (hYU.trans (Real.rpow_le_rpow_of_exponent_le hY1 hc))
  rw [Real.log_rpow hY0] at hpa hpb hpc
  have hcard₁ := Finset.card_product (boxPrimes (Y^a)) ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
  have hcard₂ := Finset.card_product (boxPrimes (Y^b)) (boxPrimes (Y^c))
  change (boxTriples Y a b c).card = _ at hcard₁
  change ((boxPrimes (Y^b)).product (boxPrimes (Y^c))).card = _ at hcard₂
  rw [hcard₂] at hcard₁
  rw [hcard₁,Nat.cast_mul,Nat.cast_mul]
  have hprod : Y^a*Y^b*Y^c=Y := by
    rw [← Real.rpow_add hY0,← Real.rpow_add hY0,hsum,Real.rpow_one]
  have hden : 0 < (a*log Y)*(b*log Y)*(c*log Y) := by positivity
  calc
    _ ≤ ((1+δ)*Y^a/(a*log Y))*
        (((1+δ)*Y^b/(b*log Y))*((1+δ)*Y^c/(c*log Y))) :=
      mul_le_mul hpa
        (mul_le_mul hpb hpc (Nat.cast_nonneg _) (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)
    _ = (1+δ)^3*(Y^a*Y^b*Y^c)/((a*log Y)*(b*log Y)*(c*log Y)) := by
      field_simp [ha0.ne',hb0.ne',hc0.ne',ht.ne']
      <;> ring
    _ = (1+δ)^3*Y/((a*log Y)*(b*log Y)*(c*log Y)) := by rw [hprod]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcube hY0.le) hden.le

end TwinH2
