import H2SplitFouvryGruppInputs
import H2QCommonDyadic

/-! Exact dyadic supports for the short prime, both long primes grouped
with ordered multiplicity, and the factors of a signed modulus weight. -/

noncomputable section
open Filter Finset Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.CommonModulusLS

namespace TwinH2.Dispersion

def fgBase (t : ℝ) : ℕ := ⌊t⌋₊+1

theorem fgBase_bounds {t : ℝ} (ht : 1 ≤ t) : t < (fgBase t:ℝ) ∧ (fgBase t:ℝ) ≤ 2*t := by
  have h := Nat.floor_le (zero_le_one.trans ht)
  have hh := Nat.lt_floor_add_one t
  simp only [fgBase,Nat.cast_add,Nat.cast_one]
  exact ⟨hh,by linarith⟩

theorem fg_short_support {t : ℝ} (ht : 1 ≤ t) :
    boxPrimes t ⊆ Ico (fgBase t) (2*fgBase t) := by
  intro n hn
  obtain ⟨_,hl,hu⟩ := mem_boxPrimes_data (zero_le_one.trans ht) hn
  have hnb := fgBase_bounds ht
  have h : ⌊t⌋₊ < n := (Nat.floor_lt (zero_le_one.trans ht)).mpr hl
  refine mem_Ico.mpr ⟨h,?_⟩
  exact_mod_cast (by linarith : (n:ℝ) < 2*(fgBase t:ℝ))

theorem fg_ordered_long_support {Y : ℝ} (hY : 1 ≤ Y) {b c : ℝ} (hbc : 0 ≤ b+c)
    (m : ℕ) (hm : primePairCoefficient (Y^b) (Y^c) m ≠ 0) :
    m ∈ Ico (fgBase (Y^(b+c))) (4*fgBase (Y^(b+c))) := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  let T := Y^(b+c)
  have hT : 1 ≤ T := Real.one_le_rpow hY hbc
  have hprod : Y^b*Y^c=T := (Real.rpow_add hY0 b c).symm
  have hc : (((boxPrimes (Y^b)).product (boxPrimes (Y^c))).filter (fun t => t.1*t.2=m)).card ≠ 0 := by
    intro hh
    exact hm (by simp only [primePairCoefficient,hh,Nat.cast_zero])
  obtain ⟨⟨p,z⟩,hmemp⟩ := card_ne_zero.mp hc
  obtain ⟨hh,hpz⟩ := mem_filter.mp hmemp
  obtain ⟨hp,hz⟩ := mem_product.mp hh
  obtain ⟨_,hpl,hpu⟩ := mem_boxPrimes_data (Real.rpow_nonneg hY0.le b) hp
  obtain ⟨_,hzl,hzu⟩ := mem_boxPrimes_data (Real.rpow_nonneg hY0.le c) hz
  change p*z=m at hpz
  subst m
  have hlow : T < (p:ℝ)*z := by
    rw [← hprod]
    exact mul_lt_mul hpl hzl.le (Real.rpow_pos_of_pos hY0 c) (Nat.cast_nonneg _)
  have hhigh : (p:ℝ)*z ≤ 4*T := by
    have h := mul_le_mul hpu hzu (Nat.cast_nonneg _) (by positivity)
    rw [← hprod]
    linarith
  have hl : ⌊T⌋₊ < p*z := (Nat.floor_lt (zero_le_one.trans hT)).mpr (by exact_mod_cast hlow)
  refine mem_Ico.mpr ⟨hl,?_⟩
  exact_mod_cast (by linarith [(fgBase_bounds hT).1] : (p:ℝ)*z < 4*(fgBase T:ℝ))

def fgLongDefect (Y a b c : ℝ) (M d : ℕ) : ℂ :=
  ∑ m ∈ Ico M (2*M), primePairCoefficient (Y^b) (Y^c) m *
    ∑ n ∈ boxPrimes (Y^a), (classDefect d 2 (m*n):ℂ)

/-- Splitting the original long variable gives precisely two disjoint blocks.
The upper edge and any double representations in the long coefficient survive. -/
theorem fg_two_long_blocks {Y : ℝ} (hY : 1 ≤ Y) {a b c : ℝ} (hbc : 0 ≤ b+c) (d : ℕ) :
    primeBoxDiscrepancy Y a b c d =
      fgLongDefect Y a b c (fgBase (Y^(b+c))) d +
      fgLongDefect Y a b c (2*fgBase (Y^(b+c))) d := by
  let L := fgBase (Y^(b+c))
  let f := fun m : ℕ => primePairCoefficient (Y^b) (Y^c) m *
    ∑ n ∈ boxPrimes (Y^a), (classDefect d 2 (m*n):ℂ)
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hL : 1 ≤ L := Nat.succ_pos _
  have hp := (fgBase_bounds (Real.one_le_rpow hY hbc)).1
  have hM : ⌊4*Y^(b+c)⌋₊ ≤ 4*L := by
    apply le_of_lt
    apply (Nat.floor_lt (by positivity)).mpr
    push_cast
    dsimp only [L]
    linarith
  have he := Linnik.long_pair_times_short_sum hY0 a b c (4*L) hM
    (fun z => (classDefect d 2 z:ℂ))
  have hcut : (∑ m ∈ Ico L (4*L), f m) = ∑ m ∈ Icc 1 (4*L), f m := by
    apply sum_subset
    · intro m hm
      exact mem_Icc.mpr ⟨hL.trans (mem_Ico.mp hm).1,(mem_Ico.mp hm).2.le⟩
    · intro m _ hm
      have hz : primePairCoefficient (Y^b) (Y^c) m = 0 := by
        by_contra hn
        exact hm (fg_ordered_long_support hY hbc _ hn)
      simp [f,hz]
  have hs : Ico L (4*L) = Ico L (2*L) ∪ Ico (2*L) (2*(2*L)) := by
    ext n
    simp only [mem_union,mem_Ico]
    omega
  have hd : Disjoint (Ico L (2*L)) (Ico (2*L) (2*(2*L))) := by
    exact disjoint_left.mpr fun n hl hr => (not_lt_of_ge (mem_Ico.mp hr).1) (mem_Ico.mp hl).2
  rw [Linnik.boxDiscrepancy_eq_classDefect_sum,← he]
  change (∑ m ∈ Icc 1 (4*L),f m) = _
  rw [← hcut,hs,sum_union hd]
  rfl

theorem fg_scale_bounds {Y a b c : ℝ} (hY : 1 ≤ Y) (hang : h2BoxAngles a b c)
    (M : ℕ) (hM : M=fgBase (Y^(b+c)) ∨ M=2*fgBase (Y^(b+c))) :
    let N := fgBase (Y^a)
    Y ≤ 2*(M:ℝ)*N ∧ 2*(M:ℝ)*N ≤ 16*Y ∧ Y^a ≤ N ∧ (N:ℝ) ≤ 2*Y^a := by
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  obtain ⟨ha,_,hb,hc,he⟩ := hang
  have hn := fgBase_bounds (Real.one_le_rpow hY (show 0≤a by linarith))
  have hm := fgBase_bounds (Real.one_le_rpow hY (show 0≤b+c by linarith))
  have hp : Y^(b+c)*Y^a=Y := by
    rw [← Real.rpow_add hY0,show b+c+a=1 by linarith,Real.rpow_one]
  have hl : Y^(b+c) ≤ (M:ℝ) := by rcases hM with rfl|rfl <;> push_cast <;> linarith
  have hu : (M:ℝ) ≤ 4*Y^(b+c) := by rcases hM with rfl|rfl <;> push_cast <;> linarith
  have hlp := mul_le_mul hl hn.1.le (Real.rpow_nonneg hY0.le a) (Nat.cast_nonneg M)
  have hup := mul_le_mul hu hn.2 (Nat.cast_nonneg _) (by positivity)
  dsimp only
  refine ⟨?_,?_,hn.1.le,hn.2⟩
  · nlinarith only [hlp,hp,mul_nonneg (show (0:ℝ) ≤ M by positivity)
      (show (0:ℝ) ≤ fgBase (Y^a) by positivity)]
  · nlinarith only [hup,hp]

theorem fg_dyadic_sum {Z : Type*} [AddCommMonoid Z] (T : ℕ) (f : ℕ → Z) :
    (∑ n ∈ Icc 1 T, f n) = ∑ j ∈ range (Nat.log2 T+1), ∑ n ∈ commonDyadicCell T j, f n := by
  symm
  simp_rw [commonDyadicCell,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  simp only [sum_ite_eq,mem_range,if_pos (common_dyadic_index hv)]

theorem fg_dyadic_support (T j : ℕ) :
    commonDyadicCell T j ⊆ Ico (2^j) (2*(2^j)) := by
  intro n hn
  have hk := (mem_filter.mp hn).2
  have hh := Nat.lt_log2_self (n:=n)
  rw [hk] at hh
  exact mem_Ico.mpr ⟨(common_dyadic_bounds hn).1,by simpa only [pow_succ, mul_comm] using hh⟩

end TwinH2.Dispersion

#print axioms TwinH2.Dispersion.fg_ordered_long_support
#print axioms TwinH2.Dispersion.fg_two_long_blocks
#print axioms TwinH2.Dispersion.fg_scale_bounds
#print axioms TwinH2.Dispersion.fg_dyadic_sum
