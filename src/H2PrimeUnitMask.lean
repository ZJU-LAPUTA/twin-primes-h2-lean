import H2PFinite

/-! Uniform finite support of the unit-mask correction in the short-prime
zero mode. This is a finite product argument, not an estimate for characters.
It applies to the prime variable, not to an arbitrary semiprime coefficient. -/

open Finset Real
open scoped BigOperators Classical

namespace TwinH2.PrimeConditions

theorem short_prime_divisor_card_le_six {Y a θ : ℝ} {d : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    (P.filter (fun p => p ∣ d)).card ≤ 6 := by
  let S := P.filter (fun p => p ∣ d)
  have hsub : S ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hpP,hpd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1,hpd,hd.ne'⟩
  have hdiv : (∏ p ∈ S,p) ∣ d :=
    (prod_dvd_prod_of_subset S d.primeFactors id hsub).trans
      (Nat.prod_primeFactors_dvd d)
  have hprod : (∏ p ∈ S,(p : ℝ)) ≤ d := by
    have h : ((∏ p ∈ S,p : ℕ) : ℝ) ≤ d :=
      Nat.cast_le.mpr (Nat.le_of_dvd hd hdiv)
    simpa only [Nat.cast_prod] using h
  have hY0 : 0 < Y := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hbase : (Y^a)^S.card ≤ ∏ p ∈ S,(p : ℝ) := by
    calc
      _ = ∏ _p ∈ S,Y^a := by simp
      _ ≤ _ := prod_le_prod
        (fun _ _ => (Real.rpow_pos_of_pos hY0 _).le)
        (fun p hp => (hP p (mem_filter.mp hp).1).2.le)
  by_contra hn
  have hc : 7 ≤ S.card := by dsimp [S]; omega
  have hcR : (7:ℝ) ≤ S.card := by exact_mod_cast hc
  have hp : Y^(7*a) ≤ (Y^a)^S.card := by
    calc
      _ ≤ Y^(a*(S.card:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hY.le (by nlinarith)
      _ = _ := by rw [Real.rpow_mul hY0.le,Real.rpow_natCast]
  have hθa : θ < 7*a := by linarith
  have hlt : Y^θ < Y^(7*a) := Real.rpow_lt_rpow_of_exponent_lt hY hθa
  exact (not_le_of_gt hlt) (hp.trans (hbase.trans (hprod.trans hdY)))

theorem short_prime_nonunit_card_le_six {Y a θ : ℝ} {d : ℕ}
    (hY : 1 < Y) (ha : 9/100 ≤ a) (hθ : θ ≤ 73/128)
    (hd : 0 < d) (hdY : (d : ℝ) ≤ Y^θ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y^a < (p : ℝ)) :
    (P.filter (fun p => ¬p.Coprime d)).card ≤ 6 := by
  have heq : P.filter (fun p => ¬p.Coprime d) =
      P.filter (fun p => p ∣ d) := by
    apply filter_congr
    intro p hp
    rw [(hP p hp).1.coprime_iff_not_dvd]
    simp
  rw [heq]
  exact short_prime_divisor_card_le_six hY ha hθ hd hdY P hP

#print axioms short_prime_divisor_card_le_six
#print axioms short_prime_nonunit_card_le_six

end TwinH2.PrimeConditions
