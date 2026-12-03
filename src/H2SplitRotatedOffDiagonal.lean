import H2SplitBFIPhysicalRows
import H2SplitDistributionBFIPhysicalRows
import H2SplitMassRotatedTruncToSite
import H2SplitBFIGcdSummation

/-! The signed physical-row estimate, summed over every common divisor and
both signs, on the actual finite off-diagonal cell. -/

noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik

private theorem sum_four_signs (T : ℕ) (Z : Bool → Bool → ℕ → ℂ) (L : ℝ)
    (h : ∀ e v, ‖∑ t ∈ Icc 1 T, Z e v t‖≤L) :
    ‖∑ t ∈ Icc 1 T, ∑ e : Bool, ∑ v : Bool, Z e v t‖ ≤ 4*L := by
  let A (e v : Bool) := ∑ t ∈ Icc 1 T, Z e v t
  simp only [Fintype.sum_bool,sum_add_distrib]
  change ‖(A true true+A false true)+(A true false+A false false)‖ ≤ _
  calc
    _ ≤ (‖A true true‖+‖A false true‖)+(‖A true false‖+‖A false false‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (L+L)+(L+L) := add_le_add (add_le_add (h true true) (h false true))
      (add_le_add (h true false) (h false false))
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem rotated_finite_off_diagonal : RotatedFiniteOffDiagonal := by
  choose B hB hprice using physical_signed_rows_price
  have hprices := Filter.eventually_all.mpr (fun e : Bool => Filter.eventually_all.mpr (hprice e))
  have hpays := Filter.eventually_all.mpr (fun e : Bool => Filter.eventually_all.mpr
    (fun v : Bool => gcd_prices_log_saving (hB e v).le 70))
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [hprices,hpays,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 4] with Y hp hpay hY hlarge
  intro a b c hang
  dsimp only
  intro i _ j _ f hf μ hμ
  let u := min b c
  let M := Y^(1-u)
  let S := ⌊Y^(542/1000-u)⌋₊
  let Rmax := ⌊Y^(u-1/1000)⌋₊
  let U := bfiOddCell S j
  let V := bfiOddCell Rmax i
  let P := boxPrimes (Y^u)
  let D := boxModuli (Y^(541/1000:ℝ))
  let Q := 2*(2:ℝ)^j
  let R := (2:ℝ)^i
  let T := 2*(2:ℕ)^j
  let H := bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R
  have hY₁ : 1≤Y := by linarith
  have hY₀ := zero_lt_one.trans_le hY₁
  obtain ⟨hu,hU',_,hsum⟩ := fg_min_long_data hang
  change 39/100≤u at hu
  change u≤455/1000 at hU'
  have hscale : a+max b c=1-u := by dsimp only [u]; linarith
  rw [hscale] at hμ ⊢
  have hM : 4≤M := hlarge.trans (rpow_le_rpow_of_exponent_le hY₁ (by linarith))
  have hμ' : M≤μ ∧ μ≤2*M := by
    change μ∈({M,2*M}:Finset ℝ) at hμ
    simp only [mem_insert,mem_singleton] at hμ
    rcases hμ with rfl|rfl <;> constructor <;> linarith
  have hTQ : (T:ℝ)=Q := by simp [T,Q]
  have hQ₁ : 1≤Q := by
    have h := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j)
    dsimp only [Q]; linarith
  have hR₁ : 1≤R := one_le_pow₀ (by norm_num) (n:=i)
  have small (x : ℕ) (hx : x∈U) :
      x∈Icc 1 S ∧ Q/2≤(x:ℝ) ∧ (x:ℝ)≤Q := by
    obtain ⟨hpos,hle,hl,hh,_⟩ := bfiOddCell_spec hx
    refine ⟨mem_Icc.mpr ⟨hpos,hle⟩,?_,?_⟩
    · have hv : (2:ℝ)^j≤x := by exact_mod_cast hl
      dsimp only [Q]; linarith
    · dsimp only [Q]
      exact_mod_cast hh.le
  have large (r : ℕ) (hr : r∈V) :
      r∈Icc 1 Rmax ∧ R≤(r:ℝ) ∧ (r:ℝ)≤2*R := by
    obtain ⟨hpos,hle,hl,hh,_⟩ := bfiOddCell_spec hr
    dsimp only [R]
    exact ⟨mem_Icc.mpr ⟨hpos,hle⟩,by exact_mod_cast hl,by exact_mod_cast hh.le⟩
  have target_nonneg : 0≤4*Y^(1+u)/(log Y)^70 := by positivity
  change ‖bfiCellSum P U V (fun r x y p d => rotatedOffWeight f r x y p d *
    crtNonzeroTruncation μ (r*x) (r*y) p d (H (x.gcd y)))‖≤_
  obtain hu0 | ⟨x,hx⟩ := U.eq_empty_or_nonempty
  · simpa only [hu0,bfiCellSum,sum_empty,sum_const_zero,norm_zero] using target_nonneg
  obtain hv0 | ⟨z,hz⟩ := V.eq_empty_or_nonempty
  · simpa only [hv0,bfiCellSum,sum_empty,norm_zero] using target_nonneg
  have hxS : (x:ℝ)≤Y^(542/1000-u) :=
    (by exact_mod_cast (mem_Icc.mp (small x hx).1).2 : (x:ℝ)≤S).trans (Nat.floor_le (by positivity))
  have hzR : (z:ℝ)≤Y^(u-1/1000) :=
    (by exact_mod_cast (mem_Icc.mp (large z hz).1).2 : (z:ℝ)≤Rmax).trans (Nat.floor_le (by positivity))
  have hQ : Q≤2*Y^(542/1000-u) := by linarith only [(small x hx).2.1,hxS]
  have hR : R≤2*Y^(u-1/1000) := by linarith only [(large z hz).2.1,hzR,rpow_pos_of_pos hY₀ (u-1/1000)]
  have hT : (T:ℝ)≤2*Y := by
    rw [hTQ]
    apply hQ.trans
    have h := (rpow_le_rpow_of_exponent_le hY₁ (show 542/1000-u≤1 by linarith)).trans_eq (rpow_one Y)
    linarith
  have carrier : U⊆Icc 1 T := by
    intro v hv
    exact mem_Icc.mpr ⟨(bfiOddCell_spec hv).1,((bfiOddCell_spec hv).2.2.2.1).le⟩
  have hD (r : ℕ) (hr : r∈V) (s : ℕ) (hs : s∈U) : r*s∈D :=
    (rotated_full_product_mem hY₀ (large r hr).1 (small s hs).1).mpr
      ⟨(bfiOddCell_spec hr).2.2.2.2,(bfiOddCell_spec hs).2.2.2.2⟩
  let Z (e v : Bool) (t : ℕ) := ∑ row ∈ physicalShiftRows e t V (reducedGcdAxis t U) P,
    ((row.r:ℂ)*star (f (t*row.s))) *
      bfiSignedPhysicalRow D (reducedGcdAxis t U) t (H t) μ f v row
  have hbound (e v : Bool) : ‖∑ t ∈ Icc 1 T, Z e v t‖≤Y^(1+u)/(log Y)^70 := by
    apply hpay e v u T hT
    intro t ht
    obtain ⟨ht₀,ht'⟩ := mem_Icc.mp ht
    have htQ : (t:ℝ)≤Q := (by exact_mod_cast ht' : (t:ℝ)≤T).trans_eq hTQ
    exact hp e v a b c hang Q R μ hQ₁ hQ hR₁ hR hM hμ'.1 hμ'.2 t ht₀ htQ
      (reducedGcdAxis t U) V (fun k hk => small _ ((mem_reducedGcdAxis ht₀ U).mp hk)) large
      (physicalShiftRows e t V (reducedGcdAxis t U) P)
      (fun y hy => physical_shift_rows_spec e t ht₀ V _ P (fun r hr => (bfiOddCell_spec hr).1) hy)
      f (fun k hk => hf _ ((mem_reducedGcdAxis ht₀ U).mp hk))
  have hid := bfiCellSum_truncation_all_gcd_physical_rows P U V D T carrier hD H μ f
  change bfiCellSum P U V _ = ∑ t ∈ Icc 1 T, ∑ e : Bool, ∑ v : Bool, Z e v t at hid
  calc
    _ = ‖∑ t ∈ Icc 1 T, ∑ e : Bool, ∑ v : Bool, Z e v t‖ := congrArg norm hid
    _ ≤ 4*(Y^(1+u)/(log Y)^70) := sum_four_signs T Z _ hbound
    _ = _ := by dsimp only [u]; ring

#print axioms rotated_finite_off_diagonal
end TwinH2.Linnik
