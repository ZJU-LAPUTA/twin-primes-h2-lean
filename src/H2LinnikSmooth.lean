import H2LinnikWeighted
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySmoothCutoff
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson

/-!
# Smoothing on the actual long-prime-pair support

The long coefficient is supported in (M,4M], not in a dyadic interval starting
at zero. Two copies of one fixed bump cover this true support. Harmonic Cauchy
retains a shared q, arbitrary complex g, and the literal modulus carrier.
No estimate on the resulting smooth energy is asserted here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

theorem primePairCoefficient_real_support {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {n : ℕ} (hn : primePairCoefficient u v n ≠ 0) :
    u*v < (n:ℝ) ∧ (n:ℝ) ≤ 4*u*v := by
  have hcard : (((TwinH2.boxPrimes u).product (TwinH2.boxPrimes v)).filter
      (fun t => t.1*t.2=n)).card ≠ 0 := by
    intro hh
    apply hn
    simp only [primePairCoefficient, hh, Nat.cast_zero]
  obtain ⟨t,ht⟩ := card_ne_zero.mp hcard
  obtain ⟨hts,htn⟩ := mem_filter.mp ht
  obtain ⟨ht1,ht2⟩ := mem_product.mp hts
  obtain ⟨hp1,hlo1,hhi1⟩ := mem_boxPrimes_data hu.le ht1
  obtain ⟨hp2,hlo2,hhi2⟩ := mem_boxPrimes_data hv.le ht2
  have he : (t.1:ℝ)*t.2 = n := by exact_mod_cast htn
  constructor
  · rw [← he]
    exact (mul_lt_mul_of_pos_right hlo1 hv).trans
      (mul_lt_mul_of_pos_left hlo2 (hu.trans hlo1))
  · rw [← he]
    calc
      _ ≤ (2*u)*(2*v) := mul_le_mul hhi1 hhi2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring

def pairSmoothSupport (M : ℝ) : Finset ℕ :=
  dyadicCutoffNatSupport M ∪ dyadicCutoffNatSupport (2*M)

def pairSmoothWeight (M : ℝ) (m : ℕ) : ℝ :=
  scaledDyadicCutoff M m + scaledDyadicCutoff (2*M) m

theorem pairSmoothWeight_nonneg (M : ℝ) (m : ℕ) : 0 ≤ pairSmoothWeight M m :=
  add_nonneg (scaledDyadicCutoff_nonneg _ _) (scaledDyadicCutoff_nonneg _ _)

theorem pairSmoothWeight_covers {M : ℝ} (hM : 0 < M) {m : ℕ}
    (hlo : M ≤ (m:ℝ)) (hhi : (m:ℝ) ≤ 4*M) :
    m ∈ pairSmoothSupport M ∧ 1 ≤ pairSmoothWeight M m := by
  by_cases hm : (m:ℝ) ≤ 2*M
  · have he : scaledDyadicCutoff M m = 1 := scaledDyadicCutoff_eq_one hM ⟨hlo,hm⟩
    refine ⟨mem_union_left _ (scaledDyadicCutoff_mem_natSupport hM m (by rw [he]; norm_num)), ?_⟩
    unfold pairSmoothWeight
    rw [he]
    linarith [scaledDyadicCutoff_nonneg (2*M) (m:ℝ)]
  · have he : scaledDyadicCutoff (2*M) m = 1 :=
      scaledDyadicCutoff_eq_one (by positivity) ⟨by linarith,by linarith⟩
    refine ⟨mem_union_right _ (scaledDyadicCutoff_mem_natSupport (by positivity) m
      (by rw [he]; norm_num)), ?_⟩
    unfold pairSmoothWeight
    rw [he]
    linarith [scaledDyadicCutoff_nonneg M (m:ℝ)]

theorem norm_sum_mul_sq_le_supported_majorant (T U : Finset ℕ)
    (α K : ℕ → ℂ) (w : ℕ → ℝ)
    (hw : ∀ m ∈ U, 0 ≤ w m)
    (hcover : ∀ m ∈ T, α m ≠ 0 → m ∈ U ∧ 1 ≤ w m) :
    ‖∑ m ∈ T, α m*K m‖^2 ≤
      (∑ m ∈ T, ‖α m‖^2) * (∑ m ∈ U, w m*‖K m‖^2) := by
  let V := T.filter (fun m => α m ≠ 0)
  have hVT : V ⊆ T := filter_subset _ _
  have hVU : V ⊆ U := fun m hm =>
    (hcover m (mem_filter.mp hm).1 (mem_filter.mp hm).2).1
  have he : (∑ m ∈ T, α m*K m) = ∑ m ∈ V, α m*K m := by
    symm
    apply sum_subset hVT
    intro m hm hnot
    have ha : α m = 0 := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hm,h⟩)
    rw [ha,zero_mul]
  rw [he]
  apply (norm_sum_mul_sq_le V α K).trans
  have hα : (∑ m ∈ V, ‖α m‖^2) ≤ ∑ m ∈ T, ‖α m‖^2 :=
    sum_le_sum_of_subset_of_nonneg hVT (fun _ _ _ => sq_nonneg _)
  have hK : (∑ m ∈ V, ‖K m‖^2) ≤ ∑ m ∈ U, w m*‖K m‖^2 := by
    calc
      _ ≤ ∑ m ∈ V, w m*‖K m‖^2 := by
        apply sum_le_sum
        intro m hm
        have hc := (hcover m (mem_filter.mp hm).1 (mem_filter.mp hm).2).2
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg ‖K m‖)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hVU
        (fun m hm _ => mul_nonneg (hw m hm) (sq_nonneg _))
  exact mul_le_mul hα hK (sum_nonneg (fun _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _))

def smoothWeightedBlockEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  ∑ q ∈ factorRange R, (q:ℝ) *
    ∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m *
      ‖blockKernel P D S g q m‖^2

def pairSmoothBlockEnergy (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  smoothWeightedBlockEnergy P D R S g M +
    smoothWeightedBlockEnergy P D R S g (2*M)

theorem pairSmoothBlockEnergy_nonneg (P D : Finset ℕ) (R S : ℝ)
    (g : ℕ → ℂ) (M : ℝ) : 0 ≤ pairSmoothBlockEnergy P D R S g M := by
  unfold pairSmoothBlockEnergy smoothWeightedBlockEnergy
  exact add_nonneg
    (sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _) (sq_nonneg _)))))
    (sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun _ _ => mul_nonneg (scaledDyadicCutoff_nonneg _ _) (sq_nonneg _)))))

theorem pairSmooth_sum {M : ℝ} (hM : 0 < M) (F : ℕ → ℝ) :
    (∑ m ∈ pairSmoothSupport M, pairSmoothWeight M m*F m) =
      (∑ m ∈ dyadicCutoffNatSupport M, scaledDyadicCutoff M m*F m) +
      (∑ m ∈ dyadicCutoffNatSupport (2*M), scaledDyadicCutoff (2*M) m*F m) := by
  unfold pairSmoothWeight
  simp only [add_mul,sum_add_distrib]
  congr 1
  · symm
    apply sum_subset (subset_union_left : dyadicCutoffNatSupport M ⊆ pairSmoothSupport M)
    intro m hm hnot
    have hz : scaledDyadicCutoff M m = 0 := by
      by_contra h
      exact hnot (scaledDyadicCutoff_mem_natSupport hM m h)
    rw [hz,zero_mul]
  · symm
    apply sum_subset (subset_union_right : dyadicCutoffNatSupport (2*M) ⊆ pairSmoothSupport M)
    intro m hm hnot
    have hz : scaledDyadicCutoff (2*M) m = 0 := by
      by_contra h
      exact hnot (scaledDyadicCutoff_mem_natSupport (by positivity) m h)
    rw [hz,zero_mul]

theorem pairSmoothBlockEnergy_eq {M : ℝ} (hM : 0 < M)
    (P D : Finset ℕ) (R S : ℝ) (g : ℕ → ℂ) :
    pairSmoothBlockEnergy P D R S g M =
      ∑ q ∈ factorRange R, (q:ℝ)*
        ∑ m ∈ pairSmoothSupport M, pairSmoothWeight M m*‖blockKernel P D S g q m‖^2 := by
  unfold pairSmoothBlockEnergy smoothWeightedBlockEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [pairSmooth_sum hM]
  ring

theorem signed_error_sq_le_smooth_blocks {Y a b c : ℝ} (hY : 0 < Y)
    (hsum : a+b+c=1) (Q R S : ℝ) (hR : 1 ≤ R)
    (D : Finset ℕ) (hD : D ⊆ TwinH2.boxModuli Q)
    {f g : ArithmeticFunction ℂ} (hf : OrderOneAt R f) (hg : OrderOneAt S g) :
    ‖∑ d ∈ D, (f*g) d*TwinH2.primeBoxDiscrepancy Y a b c d‖^2 ≤
      16*(1+Real.log R)*Y^(1-a)*
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) := by
  let M := ⌊4*Y^(b+c)⌋₊
  let β := primePairCoefficient (Y^b) (Y^c)
  let K := blockKernel (TwinH2.boxPrimes (Y^a)) D S g
  have hpair (q : ℕ) :
      ‖∑ m ∈ Icc 1 M, β m*K q m‖^2 ≤
        (∑ m ∈ Icc 1 M, ‖β m‖^2)*
          (∑ m ∈ pairSmoothSupport (Y^(b+c)), pairSmoothWeight (Y^(b+c)) m*‖K q m‖^2) := by
    apply norm_sum_mul_sq_le_supported_majorant _ _ _ _ _
      (fun m _ => pairSmoothWeight_nonneg _ m)
    intro m hm hβ
    have hbounds := primePairCoefficient_real_support (Real.rpow_pos_of_pos hY b)
      (Real.rpow_pos_of_pos hY c) hβ
    rw [← Real.rpow_add hY] at hbounds
    apply pairSmoothWeight_covers (Real.rpow_pos_of_pos hY _)
    · exact hbounds.1.le
    · simpa only [mul_assoc,Real.rpow_add hY] using hbounds.2
  rw [signed_error_eq_blocks hY a b c M le_rfl Q R S D hD hf hg]
  apply (norm_sum_mul_sq_le_harmonic _ (by
    intro q hq
    exact (mem_Icc.mp hq).1) _ _).trans
  have hb :
      (∑ q ∈ factorRange R, (q:ℝ)*‖∑ m ∈ Icc 1 M, β m*K q m‖^2) ≤
        (∑ m ∈ Icc 1 M, ‖β m‖^2) *
          pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) := by
    rw [pairSmoothBlockEnergy_eq (Real.rpow_pos_of_pos hY _),mul_sum]
    apply sum_le_sum
    intro q hq
    exact (mul_le_mul_of_nonneg_left (hpair q) (Nat.cast_nonneg q : (0:ℝ)≤q)).trans_eq (by ring)
  have hfn : 0 ≤ (∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) :=
    sum_nonneg (fun q _ => div_nonneg (sq_nonneg ‖f q‖) (Nat.cast_nonneg q))
  have hfirst := mul_le_mul_of_nonneg_left hb hfn
  apply hfirst.trans
  have hh := factorRange_harmonic_energy_le hR hf
  have hβ := long_prime_pair_energy hY hsum
  have hp := mul_le_mul hh hβ (sum_nonneg (fun _ _ => sq_nonneg _))
    (show 0 ≤ 1+Real.log R by linarith [Real.log_nonneg hR])
  calc
    _ = ((∑ q ∈ factorRange R, ‖f q‖^2/(q:ℝ)) *
        (∑ m ∈ Icc 1 M, ‖β m‖^2))*
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) := by ring
    _ ≤ ((1+Real.log R)*(16*Y^(1-a)))*
        pairSmoothBlockEnergy (TwinH2.boxPrimes (Y^a)) D R S g (Y^(b+c)) :=
      mul_le_mul_of_nonneg_right hp (pairSmoothBlockEnergy_nonneg _ _ _ _ _ _)
    _ = _ := by ring

#print axioms primePairCoefficient_real_support
#print axioms norm_sum_mul_sq_le_supported_majorant
#print axioms signed_error_sq_le_smooth_blocks
end TwinH2.Linnik
