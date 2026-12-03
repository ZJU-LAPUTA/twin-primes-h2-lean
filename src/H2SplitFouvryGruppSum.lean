import H2SplitFouvryGruppBlocks

/-! Cost of assembling two long intervals and the dyadic factors of a modulus. -/

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.CommonModulusLS

namespace TwinH2.Dispersion

def fgBlockSum (Y a b c : ℝ) (M : ℕ) (U V : Finset ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ r ∈ U, ∑ s ∈ V, if (r*s).Coprime 2 then f r*g s*fgLongDefect Y a b c M (r*s) else 0

def fgPaperScale (Y a : ℝ) (M : ℕ) : ℝ := 2*(M:ℝ)*(fgBase (Y^a):ℝ)

theorem fg_modulus_partition (Q R S : ℝ) (hQ : Q=R*S) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (f g E : ℕ → ℂ) :
    (∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
       f t.1*g t.2*E (t.1*t.2)) =
    ∑ i ∈ range (Nat.log2 ⌊R⌋₊+1), ∑ j ∈ range (Nat.log2 ⌊S⌋₊+1),
      ∑ r ∈ commonDyadicCell ⌊R⌋₊ i, ∑ s ∈ commonDyadicCell ⌊S⌋₊ j,
        if (r*s).Coprime 2 then f r*g s*E (r*s) else 0 := by
  let G := fun r s : ℕ => if (r*s).Coprime 2 then f r*g s*E (r*s) else 0
  have hmem (r : ℕ) (hr : r ∈ factorRange R) (s : ℕ) (hs : s ∈ factorRange S) :
      r*s ∈ boxModuli Q ↔ (r*s).Coprime 2 := by
    have hb : r*s ∈ Icc 1 ⌊Q⌋₊ := by
      obtain ⟨hr1,hr2⟩ := mem_Icc.mp hr
      obtain ⟨hs1,hs2⟩ := mem_Icc.mp hs
      refine mem_Icc.mpr ⟨Nat.mul_pos hr1 hs1,Nat.le_floor ?_⟩
      rw [hQ,Nat.cast_mul]
      exact mul_le_mul ((Nat.cast_le.mpr hr2).trans (Nat.floor_le hR))
        ((Nat.cast_le.mpr hs2).trans (Nat.floor_le hS)) (Nat.cast_nonneg s) hR
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hb,h⟩⟩
  calc
    _ = ∑ r ∈ factorRange R, ∑ s ∈ factorRange S, G r s := by
      rw [sum_filter]
      unfold rectangle
      refine (Finset.sum_product' (factorRange R) (factorRange S) (fun r s : ℕ =>
        if r*s ∈ boxModuli Q then f r*g s*E (r*s) else 0)).trans ?_
      apply sum_congr rfl
      intro r hr
      apply sum_congr rfl
      intro s hs
      simp only [G,hmem r hr s hs]
    _ = ∑ i ∈ range (Nat.log2 ⌊R⌋₊+1), ∑ r ∈ commonDyadicCell ⌊R⌋₊ i,
        ∑ s ∈ factorRange S, G r s := fg_dyadic_sum _ _
    _ = _ := by
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ r ∈ commonDyadicCell ⌊R⌋₊ i, ∑ j ∈ range (Nat.log2 ⌊S⌋₊+1),
            ∑ s ∈ commonDyadicCell ⌊S⌋₊ j, G r s :=
          sum_congr rfl fun _ _ => fg_dyadic_sum _ _
        _ = _ := sum_comm

theorem fg_log2_cost {T Y : ℝ} (hT : 1 ≤ T) (hTY : T ≤ Y) (hY : 1 ≤ log Y) :
    ((Nat.log2 ⌊T⌋₊+1:ℕ):ℝ) ≤ (1/log 2+1)*log Y := by
  have hfloor : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by simpa using hT)
  have hl := Real.natLog_le_logb ⌊T⌋₊ 2
  rw [Real.logb,← Nat.log2_eq_log_two] at hl
  have hlog := Real.log_le_log (show 0 < (⌊T⌋₊:ℝ) by exact_mod_cast hfloor)
    ((Nat.floor_le (zero_le_one.trans hT)).trans hTY)
  have hh := div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  push_cast
  calc
    _ ≤ log Y/log 2+1 := by linarith
    _ ≤ _ := by rw [add_mul,one_mul,one_div,inv_mul_eq_div]; linarith


/-- Uniform cost of the two product blocks and logarithmically many dyadic
modulus cells. The arithmetic sequence and the angle chosen as the single
prime are supplied by the two exact blocks in hE. -/
theorem fg_sum_of_two_blocks {Y Q R S C : ℝ} (hQ : Q=R*S) (hR : 1≤R) (hS : 1≤S)
    (hRY : R≤Y) (hSY : S≤Y) (hlogY : 1≤log Y) (hY : 1≤Y) (hC : 0≤C)
    (u v w : ℝ) (L : ℕ) (E f g : ℕ → ℂ)
    (hE : ∀ d, E d = fgLongDefect Y u v w L d + fgLongDefect Y u v w (2*L) d)
    (hX : ∀ M : ℕ, M=L ∨ M=2*L → Y ≤ fgPaperScale Y u M ∧ fgPaperScale Y u M ≤ 16*Y)
    (hcell : ∀ M : ℕ, M=L ∨ M=2*L → ∀ i j : ℕ, (2^i:ℕ)≤R → (2^j:ℕ)≤S →
        ‖fgBlockSum Y u v w M (commonDyadicCell ⌊R⌋₊ i) (commonDyadicCell ⌊S⌋₊ j) f g‖ ≤
        C*fgPaperScale Y u M/(log (fgPaperScale Y u M))^32) :
    ‖∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
      f t.1*g t.2*E (t.1*t.2)‖ ≤ (32*C*(1/log 2+1)^2)*Y/(log Y)^30 := by
  let k : ℝ := 1/log 2+1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hlog0 : 0 < log Y := zero_lt_one.trans_le hlogY
  let z := fun M : ℕ => ∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
    f t.1*g t.2*fgLongDefect Y u v w M (t.1*t.2)
  let B := 16*C*Y/(log Y)^32
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpart (M : ℕ) (hM : M=L ∨ M=2*L) : ‖z M‖ ≤ (k*log Y)^2*B := by
    have hsingle (i j : ℕ) :
        ‖fgBlockSum Y u v w M (commonDyadicCell ⌊R⌋₊ i) (commonDyadicCell ⌊S⌋₊ j) f g‖ ≤ B := by
      by_cases hu : (commonDyadicCell ⌊R⌋₊ i).Nonempty
      · by_cases hv : (commonDyadicCell ⌊S⌋₊ j).Nonempty
        · obtain ⟨r0,hr0⟩ := hu
          obtain ⟨s0,hs0⟩ := hv
          have hi : ((2^i:ℕ):ℝ) ≤ R := (Nat.cast_le.mpr (common_dyadic_bounds hr0).2.2).trans (Nat.floor_le (by positivity))
          have hj : ((2^j:ℕ):ℝ) ≤ S := (Nat.cast_le.mpr (common_dyadic_bounds hs0).2.2).trans (Nat.floor_le (by positivity))
          obtain ⟨hXY,hX'⟩ := hX M hM
          have hLX := Real.log_le_log hY0 hXY
          have hn := mul_le_mul_of_nonneg_left hX' hC
          exact (hcell M hM i j hi hj).trans (div_le_div₀ (by positivity)
            (by linarith only [hn]) (pow_pos hlog0 _) (pow_le_pow_left₀ hlog0.le hLX _))
        · simpa only [fgBlockSum,not_nonempty_iff_eq_empty.mp hv,sum_empty,sum_const_zero,norm_zero] using hB
      · simpa only [fgBlockSum,not_nonempty_iff_eq_empty.mp hu,sum_empty,norm_zero] using hB
    dsimp only [z]
    rw [fg_modulus_partition Q R S hQ (zero_le_one.trans hR) (zero_le_one.trans hS)]
    calc
      _ ≤ ∑ i ∈ range (Nat.log2 ⌊R⌋₊+1), ∑ _j ∈ range (Nat.log2 ⌊S⌋₊+1), B :=
        (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => hsingle i j))
      _ = ((Nat.log2 ⌊R⌋₊+1:ℕ):ℝ)*(((Nat.log2 ⌊S⌋₊+1:ℕ):ℝ)*B) := by simp
      _ ≤ _ := by
        rw [← mul_assoc,pow_two]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (fg_log2_cost hR hRY hlogY)
          (fg_log2_cost hS hSY hlogY) (by positivity) (mul_nonneg hk hlog0.le)) hB
  have hsplit : (∑ t ∈ (rectangle R S).filter (fun t => t.1*t.2 ∈ boxModuli Q),
      f t.1*g t.2*E (t.1*t.2)) = z L + z (2*L) := by
    simp only [hE,mul_add,sum_add_distrib,z]
  rw [hsplit]
  calc
    _ ≤ ‖z L‖ + ‖z (2*L)‖ := norm_add_le _ _
    _ ≤ (k*log Y)^2*B + (k*log Y)^2*B :=
      add_le_add (hpart L (Or.inl rfl)) (hpart (2*L) (Or.inr rfl))
    _ = _ := by dsimp [B,k]; field_simp; ring

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_sum_of_two_blocks
