import H2CenteredResidues
import H2PrimeConductorEnergy
import BombieriVinogradov.Proof.LargeSieve.CharacterOrthogonality
import BombieriVinogradov.Helpers.DirichletCharacter.PrincipalValues

/-!
# Parseval for the literal reduced-residue variance

The principal character is removed exactly.  This identifies the finite
centered residue variance with the normalized nonprincipal character energy,
then applies the separately proved imprimitive-mask perturbation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open BombieriVinogradov.LargeSieve
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

theorem nat_character_pair_orthogonality {q : ℕ} [NeZero q] (n1 n2 : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      star (χ (n1 : ZMod q)) * χ (n2 : ZMod q)) =
      if WCompatible q q n1 n2 then (q.totient : ℂ) else 0 := by
  by_cases hn1 : n1.Coprime q
  · let u : (ZMod q)ˣ := ZMod.unitOfCoprime n1 hn1
    have hu : (u : ZMod q) = (n1 : ZMod q) := rfl
    have hs (χ : DirichletCharacter ℂ q) :
        star (χ (n1 : ZMod q)) = χ ((n1 : ZMod q)⁻¹) := by
      simpa only [hu] using star_character_apply_unit χ u
    simp_rw [hs]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      ((ZMod.isUnit_iff_coprime n1 q).mpr hn1)]
    have he : WCompatible q q n1 n2 ↔ (n1 : ZMod q) = (n2 : ZMod q) := by
      constructor
      · intro h
        apply (ZMod.natCast_eq_natCast_iff n1 n2 q).mpr
        simpa only [Nat.gcd_self] using h.2.2
      · intro h
        have hn2 : n2.Coprime q := (ZMod.isUnit_iff_coprime n2 q).mp
          (h ▸ (ZMod.isUnit_iff_coprime n1 q).mpr hn1)
        exact ⟨hn1, hn2, by
          simpa only [Nat.gcd_self] using (ZMod.natCast_eq_natCast_iff n1 n2 q).mp h⟩
    simp only [he]
  · have hz (χ : DirichletCharacter ℂ q) : χ (n1 : ZMod q) = 0 :=
      χ.map_nonunit (by simpa only [ZMod.isUnit_iff_coprime] using hn1)
    have hc : ¬WCompatible q q n1 n2 := fun h => hn1 h.1
    simp only [hz, star_zero, zero_mul, sum_const_zero, if_neg hc]

theorem finite_prime_character_parseval (P : Finset ℕ) {q : ℕ} [NeZero q] :
    (∑ χ : DirichletCharacter ℂ q, ‖finitePrimeCharacterSum P q χ‖^2) =
      (q.totient : ℝ) * ∑ b ∈ betaReducedResidues q,
        (betaResidueMass P (fun _ => 1) q q b)^2 := by
  have hC :
      (∑ χ : DirichletCharacter ℂ q,
        star (finitePrimeCharacterSum P q χ) * finitePrimeCharacterSum P q χ) =
      (q.totient : ℂ) * ∑ b ∈ betaReducedResidues q,
        (betaResidueMass P (fun _ => 1) q q b : ℂ)^2 := by
    calc
      _ = ∑ n1 ∈ P, ∑ n2 ∈ P, ∑ χ : DirichletCharacter ℂ q,
          star (χ (n1 : ZMod q)) * χ (n2 : ZMod q) := by
        simp only [finitePrimeCharacterSum, star_sum, sum_mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro n1 hn1
        rw [sum_comm]
      _ = ∑ n1 ∈ P, ∑ n2 ∈ P,
          if WCompatible q q n1 n2 then (q.totient : ℂ) else 0 := by
        simp_rw [nat_character_pair_orthogonality]
      _ = (q.totient : ℂ) * ∑ n1 ∈ P, ∑ n2 ∈ P,
          if WCompatible q q n1 n2 then (1 : ℂ) else 0 := by
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro n1 hn1
        apply sum_congr rfl
        intro n2 hn2
        split_ifs <;> simp
      _ = _ := by
        congr 1
        have hr := compatible_beta_sum_eq_residue_products P (fun _ => 1)
          (q := q) (r := q) (NeZero.pos q)
        have hrC := congrArg Complex.ofReal hr
        push_cast at hrC
        simpa only [Nat.gcd_self, one_mul, pow_two, apply_ite,
          Complex.ofReal_one, Complex.ofReal_zero] using hrC
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using hC

theorem finite_prime_character_principal (P : Finset ℕ) (q : ℕ) :
    finitePrimeCharacterSum P q 1 = (coprimeMass P (fun _ => 1) q : ℂ) := by
  unfold finitePrimeCharacterSum coprimeMass
  push_cast
  apply sum_congr rfl
  intro p hp
  rw [BombieriVinogradov.DirichletCharacter.principal_natCast_eq_indicator]
  split_ifs <;> simp

/-- Exact equality; no prime theorem or asymptotic estimate is used here. -/
theorem shortResidueVariance_eq_character_energy (P : Finset ℕ)
    {q : ℕ} [NeZero q] :
    shortResidueVariance P q = nonprincipalCharacterEnergy P q := by
  classical
  letI : DecidableEq (DirichletCharacter ℂ q) := fun x y => Classical.propDecidable (x = y)
  have h1 : ‖finitePrimeCharacterSum P q 1‖^2 =
      (coprimeMass P (fun _ => 1) q)^2 := by
    rw [finite_prime_character_principal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hs := sum_erase_add (univ : Finset (DirichletCharacter ℂ q))
    (fun χ => ‖finitePrimeCharacterSum P q χ‖^2)
    (mem_univ (1 : DirichletCharacter ℂ q))
  rw [h1, finite_prime_character_parseval] at hs
  have hid := beta_covariance_identity P (fun _ => 1) (q := q) (r := q) (NeZero.pos q)
  simp only [Nat.gcd_self, betaCovariance] at hid
  have he : shortResidueVariance P q =
      (∑ b ∈ betaReducedResidues q, (betaResidueMass P (fun _ => 1) q q b)^2) -
        (coprimeMass P (fun _ => 1) q)^2 / (q.totient : ℝ) := by
    simpa only [shortResidueVariance, shortResidueCenter, pow_two] using hid.symm
  have hφ : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold nonprincipalCharacterEnergy
  rw [he]
  apply (eq_div_iff hφ).mpr
  field_simp
  simpa only [mul_comm] using (eq_sub_of_add_eq hs).symm

/-- Both actual coprime masks and the imprimitive conductor mask are paid
without making the sequence depend on the primitive character. -/
theorem short_prime_betaCovariance_le_primitive {Y a θ : ℝ} {d1 d2 : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hd1Y : (d1 : ℝ) ≤ Y^θ) (hd2Y : (d2 : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    |betaCovariance P (fun _ => 1) d1 d2| ≤
      4*primitiveDivisorCharacterEnergy P (d1.gcd d2)+216 := by
  letI : NeZero (d1.gcd d2) := ⟨(Nat.gcd_pos_of_pos_left d2 hd1).ne'⟩
  have hGle : ((d1.gcd d2 : ℕ) : ℝ) ≤ (d1 : ℝ) := by
    exact_mod_cast Nat.gcd_le_left d2 hd1
  have hGY : ((d1.gcd d2 : ℕ) : ℝ) ≤ Y^θ := hGle.trans hd1Y
  have hc := short_prime_betaCovariance_le hY ha hθ hd1 hd2 hd1Y hd2Y P hP
  rw [shortResidueVariance_eq_character_energy] at hc
  have he := short_prime_nonprincipal_energy_le hY ha hθ hGY P hP
  linarith

#print axioms nat_character_pair_orthogonality
#print axioms finite_prime_character_parseval
#print axioms shortResidueVariance_eq_character_energy
#print axioms short_prime_betaCovariance_le_primitive
end TwinH2.Linnik
