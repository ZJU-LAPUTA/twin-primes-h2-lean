import H2SplitFouvryGruppBlocks

/-! Switching the single-prime sequence to the smaller of the two long
prime boxes. All dyadic modulus cells fit Case (C.3) of Lemma 5. -/

noncomputable section
open Real Set Finset Filter
open scoped BigOperators Topology Classical
open TwinH2.PrimeConditions

namespace TwinH2.Dispersion

def fgC3 (v r s eps : ℝ) : Prop :=
  s+eps ≤ v ∧ v ≤ 1/2-r/2-eps ∧ v ≤ 2-5*r-s-eps ∧ v ≤ 1-2*r-s/2-eps

theorem fg_min_long_data {a b c : ℝ} (hang : h2BoxAngles a b c) :
    39/100 ≤ min b c ∧ min b c ≤ 455/1000 ∧ 0 ≤ a+max b c ∧
      (a+max b c)+min b c=1 := by
  obtain ⟨ha,hA,hb,hc,he⟩ := hang
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨hb,by linarith,by linarith,by linarith⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨hc,by linarith,by linarith,by linarith⟩

theorem fg_c3_supports (u : ℝ) : (542/1000-u)+(u-1/1000)=(541/1000:ℝ) := by ring

private theorem fg_flat (Y a b c : ℝ) (d : ℕ) :
    primeBoxDiscrepancy Y a b c d =
      ∑ n ∈ boxPrimes (Y^a), ∑ p ∈ boxPrimes (Y^b), ∑ q ∈ boxPrimes (Y^c),
        (classDefect d 2 (n*p*q):ℂ) := by
  rw [Linnik.boxDiscrepancy_eq_classDefect_sum]
  unfold boxTriples tripleProduct
  refine (sum_product' (boxPrimes (Y^a)) ((boxPrimes (Y^b)).product (boxPrimes (Y^c)))
    (fun n pq => (classDefect d 2 (n*pq.1*pq.2):ℂ))).trans ?_
  exact sum_congr rfl fun n _ => sum_product' (boxPrimes (Y^b)) (boxPrimes (Y^c))
    (fun p q => (classDefect d 2 (n*p*q):ℂ))

private theorem fg_swap_first (Y a b c : ℝ) (d : ℕ) :
    primeBoxDiscrepancy Y a b c d = primeBoxDiscrepancy Y b a c d := by
  rw [fg_flat,fg_flat]
  calc
    _ = ∑ p ∈ boxPrimes (Y^b), ∑ n ∈ boxPrimes (Y^a), ∑ q ∈ boxPrimes (Y^c),
      (classDefect d 2 (n*p*q):ℂ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro n _
      rw [Nat.mul_comm n p]

private theorem fg_swap_last (Y a b c : ℝ) (d : ℕ) :
    primeBoxDiscrepancy Y a b c d = primeBoxDiscrepancy Y a c b d := by
  rw [fg_flat,fg_flat]
  apply sum_congr rfl
  intro n _
  calc
    _ = ∑ q ∈ boxPrimes (Y^c), ∑ p ∈ boxPrimes (Y^b), (classDefect d 2 (n*p*q):ℂ) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro p _
      rw [Nat.mul_right_comm n p q]

theorem fg_smaller_long_prime (Y a b c : ℝ) (d : ℕ) :
    primeBoxDiscrepancy Y a b c d = primeBoxDiscrepancy Y (min b c) a (max b c) d := by
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact fg_swap_first _ _ _ _ _
  · rw [min_eq_right h,max_eq_left h]
    exact (fg_swap_last Y a b c d).trans (fg_swap_first _ _ _ _ _)

/-- Equality for the original box, including both interpretations of a
product when the prime intervals overlap and every coprime main term. -/
theorem fg_rotated_two_long_blocks {Y a b c : ℝ} (hY : 1 ≤ Y) (hang : h2BoxAngles a b c) (d : ℕ) :
    let u := min b c
    let w := max b c
    let L := fgBase (Y^(a+w))
    primeBoxDiscrepancy Y a b c d = fgLongDefect Y u a w L d + fgLongDefect Y u a w (2*L) d := by
  dsimp only
  exact (fg_smaller_long_prime Y a b c d).trans (fg_two_long_blocks hY (fg_min_long_data hang).2.2.1 d)

/-- Convert actual rounded dyadic group sizes on the new prime coordinate. -/
theorem fg_rotated_scales {Y a b c : ℝ} (hY : 1 ≤ Y) (hang : h2BoxAngles a b c)
    (M : ℕ) (hM : M=fgBase (Y^(a+max b c)) ∨ M=2*fgBase (Y^(a+max b c))) :
    let N := fgBase (Y^(min b c))
    Y ≤ 2*(M:ℝ)*N ∧ 2*(M:ℝ)*N ≤ 16*Y ∧ Y^(min b c) ≤ N ∧ (N:ℝ) ≤ 2*Y^(min b c) := by
  have hY0 := zero_lt_one.trans_le hY
  obtain ⟨hu,_,hv,he⟩ := fg_min_long_data hang
  have hn := fgBase_bounds (Real.one_le_rpow hY (show 0 ≤ min b c by linarith))
  have hm := fgBase_bounds (Real.one_le_rpow hY hv)
  have hp : Y^(a+max b c)*Y^(min b c)=Y := by rw [← Real.rpow_add hY0,he,Real.rpow_one]
  have hl : Y^(a+max b c) ≤ (M:ℝ) := by rcases hM with rfl|rfl <;> push_cast <;> linarith
  have hh : (M:ℝ) ≤ 4*Y^(a+max b c) := by rcases hM with rfl|rfl <;> push_cast <;> linarith
  have hlp := mul_le_mul hl hn.1.le (Real.rpow_nonneg hY0.le _) (Nat.cast_nonneg M)
  have hup := mul_le_mul hh hn.2 (Nat.cast_nonneg _) (by positivity)
  dsimp only
  refine ⟨?_,?_,hn.1.le,hn.2⟩
  · nlinarith only [hlp,hp,mul_nonneg (show (0:ℝ) ≤ M by positivity)
      (show (0:ℝ) ≤ fgBase (Y^min b c) by positivity)]
  · nlinarith only [hup,hp]


theorem fg_rotated_bfi_scales {Y a b c : ℝ} (hY : 1 ≤ Y) (hang : h2BoxAngles a b c)
    (M : ℕ) (hM : M=fgBase (Y^(a+max b c)) ∨ M=2*fgBase (Y^(a+max b c))) :
    let N := fgBase (Y^(min b c))
    Y ≤ (M:ℝ)*N ∧ (M:ℝ)*N ≤ 8*Y := by
  have hY0 := zero_lt_one.trans_le hY
  obtain ⟨hu,_,hv,he⟩ := fg_min_long_data hang
  have hn := fgBase_bounds (Real.one_le_rpow hY (show 0 ≤ min b c by linarith))
  have hm := fgBase_bounds (Real.one_le_rpow hY hv)
  have hMlo : Y^(a+max b c) ≤ (M:ℝ) := by rcases hM with rfl|rfl <;> push_cast <;> linarith
  have hlo := mul_le_mul hMlo hn.1.le (Real.rpow_nonneg hY0.le _) (Nat.cast_nonneg M)
  rw [← Real.rpow_add hY0,he,Real.rpow_one] at hlo
  have hhi := (fg_rotated_scales hY hang M hM).2.1
  exact ⟨hlo,by linarith only [hhi]⟩

/-- The dyadic position perturbations include a full endpoint factor two
on each axis and the two possible lengths of the composite sequence. -/
theorem fg_rotated_actual_logs :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ X N R S : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        0 < R → R ≤ 2*Y^(542/1000-u) → 0 < S → S ≤ 2*Y^(u-1/1000) →
        |log N/log X-u| ≤ 1/10000 ∧ log R/log X ≤ 542/1000-u+1/10000 ∧
        log S/log X ≤ u-1/1000+1/10000 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10000*log 16),
    eventually_ge_atTop (16:ℝ)] with Y hlarge hY
  intro a b c hang
  dsimp only
  intro X N R S hXY hX' hN hN' hR hR' hS hS'
  obtain ⟨hu,hU,_,_⟩ := fg_min_long_data hang
  let u := min b c
  change 39/100 ≤ u at hu
  change u ≤ 455/1000 at hU
  have hY0 : 0 < Y := by linarith
  have hX0 := hY0.trans_le hXY
  have hLX : 0 < log X := log_pos (by linarith)
  have hlog := log_le_log hY0 hXY
  have hadd := log_le_log hX0 hX'
  rw [log_mul (by norm_num) hY0.ne'] at hadd
  have hl2 : log (2:ℝ) ≤ log 16 := log_le_log (by norm_num) (by norm_num)
  have ht {T e : ℝ} (hp : 0<T) (he : 0≤e) (hc : T≤2*Y^e) :
      log T/log X ≤ e+1/10000 := by
    have ht' := log_le_log hp hc
    rw [log_mul (by norm_num) (Real.rpow_pos_of_pos hY0 e).ne',log_rpow hY0] at ht'
    apply (div_le_iff₀ hLX).mpr
    linarith only [ht',hl2,hlarge,hlog,mul_le_mul_of_nonneg_left hlog he]
  have hr := ht hR (show 0≤542/1000-u by linarith) hR'
  have hs := ht hS (show 0≤u-1/1000 by linarith) hS'
  have ha : 0 ≤ u := by linarith
  have hvu := ht ((Real.rpow_pos_of_pos hY0 u).trans_le hN) ha hN'
  have hvl : u-1/10000 ≤ log N/log X := by
    apply (le_div_iff₀ hLX).mpr
    have hn := log_le_log (Real.rpow_pos_of_pos hY0 u) hN
    rw [log_rpow hY0] at hn
    linarith only [hn,hadd,hlarge,hlog,mul_le_mul_of_nonneg_left hadd ha,
      mul_le_mul_of_nonneg_right (show u≤1 by linarith) (log_nonneg (by norm_num : (1:ℝ)≤16))]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hr,hs⟩

theorem fg_c3_physical_all_cells :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ X N R S : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        0 < R → R ≤ 2*Y^(542/1000-u) → 0 < S → S ≤ 2*Y^(u-1/1000) →
        fgC3 (log N/log X) (log R/log X) (log S/log X) (1/10000) := by
  filter_upwards [fg_rotated_actual_logs] with Y hy
  intro a b c hang
  dsimp only
  intro X N R S hXY hX hN hN' hR hR' hS hS'
  obtain ⟨hv,hr,hs⟩ := hy a b c hang X N R S hXY hX hN hN' hR hR' hS hS'
  obtain ⟨hl,hu,_,_⟩ := fg_min_long_data hang
  obtain ⟨hvl,hvu⟩ := abs_le.mp hv
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The four candidate terms of the BFI (8.2) mean keep strict power
margins on actual rounded cells. Here X may equal MN or 2MN. -/
theorem fg_bfi_physical_power_margins :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ X N R S : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        0 < R → R ≤ 2*Y^(542/1000-u) → 0 < S → S ≤ 2*Y^(u-1/1000) →
        let v := log N/log X
        let q := log R/log X
        let r := log S/log X
        27/10000 ≤ 1-2*v-q ∧ 2725/100000 ≤ 2-5*v/2-4*q-r ∧
        14685/100000 ≤ 2-5*v/2-3*q-r ∧ 8322/10000 ≤ 3-3*v-4*q-r := by
  filter_upwards [fg_rotated_actual_logs] with Y hy
  intro a b c hang
  dsimp only
  intro X N R S hXY hX hN hN' hR hR' hS hS'
  obtain ⟨hv,hr,hs⟩ := hy a b c hang X N R S hXY hX hN hN' hR hR' hS hS'
  obtain ⟨hl,hu,_,_⟩ := fg_min_long_data hang
  obtain ⟨_,hvu⟩ := abs_le.mp hv
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_rotated_two_long_blocks
#print axioms TwinH2.Dispersion.fg_rotated_scales
#print axioms TwinH2.Dispersion.fg_c3_physical_all_cells

#print axioms TwinH2.Dispersion.fg_rotated_bfi_scales
#print axioms TwinH2.Dispersion.fg_bfi_physical_power_margins
