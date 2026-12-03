import H2QCommonSpacing

/-! Primitive-character large sieve on moduli that are multiples of a fixed u.
The improved separation is proved in H2QCommonSpacing. The coefficient sequence
is the same at every conductor; the explicit logarithmic LS loss is retained. -/

open Finset Real
open scoped BigOperators Classical
set_option maxHeartbeats 2000000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open AnalyticNumberTheory.LargeSieve

noncomputable local instance commonUnitFintype (q : ℕ) : Fintype (ZMod q)ˣ :=
  Fintype.ofFinite _

theorem common_charReal_eq_additivePhase (x : ℝ) :
    charReal x = additivePhase x := by
  simp only [charReal,additivePhase,circleMap_zero,one_mul]
    <;> congr 1 <;> push_cast <;> ring

noncomputable def commonDirectSample (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    {Q : ℕ} (i : FareyIndex Q) : ℂ :=
  ∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*(fareyValue i:ℝ))*a n

theorem interval_residue_eq_common_sample {Q q : ℕ} [NeZero q]
    (hq : q ∈ Icc 1 Q) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (z : (ZMod q)ˣ) :
    intervalAdditiveResidueSum a M N q z =
      commonDirectSample a M N (⟨⟨q,hq⟩,z⟩ : FareyIndex Q) := by
  unfold intervalAdditiveResidueSum commonDirectSample fareyValue
  apply sum_congr rfl
  intro n hn
  rw [← additivePhase_int_unitFraction n z,← common_charReal_eq_additivePhase]
  ring

theorem common_modulus_energy_eq (u V : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q), modulusAdditiveEnergy a M N q) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
  simp only [commonIndices,sum_filter]
  rw [sum_fareyIndices_eq_sum_attach]
  rw [← Finset.sum_attach (Icc 1 (u*V))
    (fun q => if u ∣ q then modulusAdditiveEnergy a M N q else 0)]
  apply sum_congr rfl
  intro q hq
  letI : NeZero q.1 := ⟨Nat.ne_of_gt (mem_Icc.mp q.2).1⟩
  by_cases hd : u ∣ q.1
  · simp only [hd,if_true]
    rw [modulusAdditiveEnergy_eq]
    apply sum_congr rfl
    intro z hz
    rw [interval_residue_eq_common_sample q.2 a M N z]
  · simp [hd]

theorem common_direct_additive_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  have h := common_additive_large_sieve hu hV M N a
  have hi : Icc (M+1) (M+(N:ℤ)) = Ioc M (M+(N:ℤ)) := by
    ext n
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [hi] at h
  have he :
      (∑ x ∈ commonPoints u V,
        ‖∑ n ∈ Ioc M (M+N), charReal ((n:ℝ)*x)*a n‖^2) =
      ∑ i ∈ commonIndices u V, ‖commonDirectSample a M N i‖^2 := by
    unfold commonPoints commonDirectSample
    apply Finset.sum_image
    intro i hi j hj hij
    apply fareyValue_injective (u*V)
    have hij' : (fareyValue i:ℝ) = (fareyValue j:ℝ) := hij
    exact_mod_cast hij'
  rwa [he] at h

/-- A real proved sparse-modulus LS bound, with arbitrary common complex coefficients. -/
theorem common_primitive_large_sieve {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
      ((q:ℝ)/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      largeSieveBound N (1/((u:ℝ)*(V:ℝ)^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  calc
    _ ≤ ∑ q ∈ (Icc 1 (u*V)).filter (fun q => u ∣ q),
        modulusAdditiveEnergy a M N q := by
      apply sum_le_sum
      intro q hq
      letI : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hq).1).1⟩
      rw [modulusAdditiveEnergy_eq]
      exact weightedPrimitiveCharacterSum_le_additive a M N
    _ = _ := common_modulus_energy_eq u V a M N
    _ ≤ _ := common_direct_additive_sieve hu hV a M N

/-- The dyadic 1/phi conductor block pays only 1/(uV). The LS scale is
1/(u(2V)^2), so the mean-square cost is N^2/(uV)+N V times a logarithm. -/
theorem common_primitive_dyadic_block {u V : ℕ} (hu : 0 < u) (hV : 0 < V)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
      (1/(q.totient:ℝ)) *
        ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) ≤
      (1/((u:ℝ)*V)) * (largeSieveBound N (1/((u:ℝ)*(2*(V:ℝ))^2)) *
        ∑ n ∈ Ioc M (M+N), ‖a n‖^2) := by
  have huV : 0 < (u:ℝ)*V := by exact_mod_cast Nat.mul_pos hu hV
  have hsub : (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q) ⊆
      (Icc 1 (u*(2*V))).filter (fun q => u ∣ q) := by
    intro q hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨(Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hu hV).ne').trans (mem_Icc.mp hq).1,
        (mem_Icc.mp hq).2⟩,hdiv⟩
  have hmajor (q : ℕ)
      (hq : q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q)) :
      1/(q.totient:ℝ) ≤ (1/((u:ℝ)*V))*((q:ℝ)/(q.totient:ℝ)) := by
    have hlo : (u:ℝ)*V ≤ (q:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).1
    have hone : (1:ℝ) ≤ (q:ℝ)/((u:ℝ)*V) :=
      (le_div_iff₀ huV).2 (by simpa using hlo)
    calc
      _ ≤ ((q:ℝ)/((u:ℝ)*V))/(q.totient:ℝ) :=
        div_le_div_of_nonneg_right hone (Nat.cast_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
        (1/((u:ℝ)*V))*(((q:ℝ)/(q.totient:ℝ)) *
          ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2) := by
      apply sum_le_sum
      intro q hq
      exact (mul_le_mul_of_nonneg_right (hmajor q hq) (by positivity)).trans_eq (by ring)
    _ = (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc (u*V) (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 :=
      (mul_sum _ _ _).symm
    _ ≤ (1/((u:ℝ)*V)) *
        ∑ q ∈ (Icc 1 (u*(2*V))).filter (fun q => u ∣ q),
          ((q:ℝ)/(q.totient:ℝ)) *
            ∑ χ ∈ primitiveCharacters q, ‖intervalCharacterSum a M N q χ‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h := common_primitive_large_sieve hu (show 0 < 2*V by omega) a M N
      have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/((u:ℝ)*V))
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hh

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_primitive_large_sieve
#print axioms TwinH2.CommonModulusLS.common_primitive_dyadic_block
