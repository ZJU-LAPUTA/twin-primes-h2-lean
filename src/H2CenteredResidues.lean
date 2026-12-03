import H2LinnikMainMode
import H2PrimeUnitMaskNorm

/-!
# Finite perturbation of the actual centered reduced-residue vectors

The two coprimality masks are kept separately.  This file bounds the masked
covariance by the unmasked variance plus the squared sizes of the two deleted
sets.  It does not replace a covariance by an uncentered counting function.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

def shortResidueCenter (P : Finset ℕ) (G b : ℕ) : ℝ :=
  betaResidueMass P (fun _ => 1) G G b -
    coprimeMass P (fun _ => 1) G / (G.totient : ℝ)

def shortResidueVariance (P : Finset ℕ) (G : ℕ) : ℝ :=
  ∑ b ∈ betaReducedResidues G, (shortResidueCenter P G b)^2

theorem shortResidueVariance_nonneg (P : Finset ℕ) (G : ℕ) :
    0 ≤ shortResidueVariance P G := by
  exact sum_nonneg (fun _ _ => sq_nonneg _)

/-- Any set of at most k deleted terms has centered energy at most k^2.
The set need not itself consist of units. -/
theorem shortResidueVariance_le_card_sq (P : Finset ℕ) {G : ℕ}
    (hG : 0 < G) : shortResidueVariance P G ≤ (P.card : ℝ)^2 := by
  have hm0 (b : ℕ) : 0 ≤ betaResidueMass P (fun _ => 1) G G b := by
    unfold betaResidueMass
    exact sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hm1 (b : ℕ) : betaResidueMass P (fun _ => 1) G G b ≤ (P.card : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ P, (1 : ℝ) := by
        unfold betaResidueMass
        exact sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp
  have ht : coprimeMass P (fun _ => 1) G ≤ (P.card : ℝ) := by
    calc
      _ ≤ ∑ _n ∈ P, (1 : ℝ) := by
        unfold coprimeMass
        exact sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by simp
  have hid := beta_covariance_identity P (fun _ => 1) (q := G) (r := G) hG
  simp only [Nat.gcd_self, betaCovariance] at hid
  have he : shortResidueVariance P G =
      (∑ b ∈ betaReducedResidues G, (betaResidueMass P (fun _ => 1) G G b)^2) -
        (coprimeMass P (fun _ => 1) G)^2 / (G.totient : ℝ) := by
    simpa only [shortResidueVariance, shortResidueCenter, pow_two] using hid.symm
  rw [he]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues G,
        (betaResidueMass P (fun _ => 1) G G b)^2 := by
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    _ ≤ (P.card : ℝ) * ∑ b ∈ betaReducedResidues G,
        betaResidueMass P (fun _ => 1) G G b := by
      rw [mul_sum]
      apply sum_le_sum
      intro b hb
      have := mul_le_mul_of_nonneg_right (hm1 b) (hm0 b)
      simpa only [pow_two] using this
    _ = (P.card : ℝ) * coprimeMass P (fun _ => 1) G := by
      rw [sum_betaResidueMass P (fun _ => 1) hG (dvd_refl G)]
    _ ≤ (P.card : ℝ)^2 := by
      simpa only [pow_two] using mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg P.card)

/-- The exact two centers differ by the center of the literal removed set. -/
theorem centered_unit_mask_eq (P : Finset ℕ) {G d : ℕ} (hGd : G ∣ d) (b : ℕ) :
    betaResidueMass P (fun _ => 1) d G b -
        coprimeMass P (fun _ => 1) d / (G.totient : ℝ) =
      shortResidueCenter P G b -
        shortResidueCenter (P.filter (fun n => ¬n.Coprime d)) G b := by
  have hr : betaResidueMass P (fun _ => 1) G G b =
      betaResidueMass P (fun _ => 1) d G b +
      betaResidueMass (P.filter (fun n => ¬n.Coprime d)) (fun _ => 1) G G b := by
    simp only [betaResidueMass, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    by_cases hnd : n.Coprime d
    · have hnG := hnd.of_dvd_right hGd
      simp only [Nat.Coprime] at hnd hnG ⊢
      by_cases hb : Nat.ModEq G n b <;> simp [hnd, hnG, hb]
    · by_cases hnG : n.Coprime G <;> by_cases hb : Nat.ModEq G n b <;>
        simp [hnd, hnG, hb]
  have ht : coprimeMass P (fun _ => 1) G =
      coprimeMass P (fun _ => 1) d +
      coprimeMass (P.filter (fun n => ¬n.Coprime d)) (fun _ => 1) G := by
    simp only [coprimeMass, sum_filter]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    by_cases hnd : n.Coprime d
    · have hnG := hnd.of_dvd_right hGd
      simp only [Nat.Coprime] at hnd hnG ⊢
      simp [hnd, hnG]
    · by_cases hnG : n.Coprime G <;> simp [hnd, hnG]
  unfold shortResidueCenter
  rw [hr, ht]
  ring

theorem abs_centered_product_le (x e1 e2 : ℝ) :
    |(x-e1)*(x-e2)| ≤ 2*x^2+e1^2+e2^2 := by
  apply abs_le.mpr
  constructor <;>
    nlinarith [sq_nonneg (x+e1), sq_nonneg (x+e2),
      sq_nonneg ((x-e1)+(x-e2)), sq_nonneg ((x-e1)-(x-e2))]

/-- Finite covariance stability, before any analytic or prime estimate. -/
theorem betaCovariance_le_variance_removed (P : Finset ℕ) {d1 d2 : ℕ}
    (hd1 : 0 < d1) :
    |betaCovariance P (fun _ => 1) d1 d2| ≤
      2*shortResidueVariance P (d1.gcd d2) +
      ((P.filter (fun n => ¬n.Coprime d1)).card : ℝ)^2 +
      ((P.filter (fun n => ¬n.Coprime d2)).card : ℝ)^2 := by
  let G := d1.gcd d2
  have hG : 0 < G := Nat.gcd_pos_of_pos_left d2 hd1
  have he : betaCovariance P (fun _ => 1) d1 d2 =
      ∑ b ∈ betaReducedResidues G,
        (shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d1)) G b) *
        (shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d2)) G b) := by
    unfold betaCovariance
    apply sum_congr rfl
    intro b hb
    rw [centered_unit_mask_eq P (Nat.gcd_dvd_left d1 d2),
      centered_unit_mask_eq P (Nat.gcd_dvd_right d1 d2)]
  rw [he]
  calc
    _ ≤ ∑ b ∈ betaReducedResidues G,
        |(shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d1)) G b) *
        (shortResidueCenter P G b -
          shortResidueCenter (P.filter (fun n => ¬n.Coprime d2)) G b)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ betaReducedResidues G,
        (2*(shortResidueCenter P G b)^2 +
         (shortResidueCenter (P.filter (fun n => ¬n.Coprime d1)) G b)^2 +
         (shortResidueCenter (P.filter (fun n => ¬n.Coprime d2)) G b)^2) :=
      sum_le_sum (fun _ _ => abs_centered_product_le _ _ _)
    _ = 2*shortResidueVariance P G +
        shortResidueVariance (P.filter (fun n => ¬n.Coprime d1)) G +
        shortResidueVariance (P.filter (fun n => ¬n.Coprime d2)) G := by
      simp only [shortResidueVariance, sum_add_distrib, mul_sum]
    _ ≤ _ := by
      have h1 := shortResidueVariance_le_card_sq (P.filter (fun n => ¬n.Coprime d1)) hG
      have h2 := shortResidueVariance_le_card_sq (P.filter (fun n => ¬n.Coprime d2)) hG
      dsimp only [G] at *
      linarith

/-- For the actual short primes and original modulus range, deleting the
two unit masks costs at most 72 in the covariance estimate. -/
theorem short_prime_betaCovariance_le {Y a θ : ℝ} {d1 d2 : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd1 : 0 < d1) (hd2 : 0 < d2)
    (hd1Y : (d1 : ℝ) ≤ Y^θ) (hd2Y : (d2 : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    |betaCovariance P (fun _ => 1) d1 d2| ≤
      2*shortResidueVariance P (d1.gcd d2) + 72 := by
  have h1 := TwinH2.PrimeConditions.short_prime_nonunit_card_le_six
    hY ha hθ hd1 hd1Y P hP
  have h2 := TwinH2.PrimeConditions.short_prime_nonunit_card_le_six
    hY ha hθ hd2 hd2Y P hP
  have h1R : ((P.filter (fun n => ¬n.Coprime d1)).card : ℝ) ≤ 6 := by exact_mod_cast h1
  have h2R : ((P.filter (fun n => ¬n.Coprime d2)).card : ℝ) ≤ 6 := by exact_mod_cast h2
  have hn1 : (0:ℝ) ≤ (P.filter (fun n => ¬n.Coprime d1)).card := Nat.cast_nonneg _
  have hn2 : (0:ℝ) ≤ (P.filter (fun n => ¬n.Coprime d2)).card := Nat.cast_nonneg _
  have hb := betaCovariance_le_variance_removed P hd1 (d2 := d2)
  nlinarith

#print axioms shortResidueVariance_le_card_sq
#print axioms centered_unit_mask_eq
#print axioms betaCovariance_le_variance_removed
#print axioms short_prime_betaCovariance_le
end TwinH2.Linnik
