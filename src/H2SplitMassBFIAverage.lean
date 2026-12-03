import H2SplitMassBFIWeights
import H2SplitMassBFIIndex

/-! Both full-carrier determinant averages, with an arbitrarily small power
loss and a common constant chosen before the three integer cutoffs. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical

namespace TwinH2.BFISection8

/-- The unweighted conditional first moment can be used with any nonnegative
function of the two denominators. -/
theorem determinant_carrier_weight (a : ℤ) (ha : a ≠ 0) (K H J : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (hJ : 0 < J)
    (ht : ∀ n : ℕ, 0 < n → n ≤ J^2 → (n.divisors.card : ℝ) ≤ T)
    (w : ℕ → ℕ → ℝ) (hw : ∀ j b, 0 ≤ w j b) :
    (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)*
        w i.2.1.2 i.2.2.2) ≤ (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3*
      (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)*w j b) := by
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  rw [carrier_sum_fibers]
  calc
    _ = ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ))*w j b := by
      simp only [indexY,indexZ,sum_mul]
    _ ≤ ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J,
        ((a.natAbs : ℝ)*K*(H : ℝ)^2*T^3)*((j.gcd b : ℝ)*w j b) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro b hb
      obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
      obtain ⟨hb₀,hb₁⟩ := mem_Icc.mp hb
      have hJB : j*b ≤ J^2 := (Nat.mul_le_mul hj₁ hb₁).trans_eq (sq J).symm
      have hk := ht _ (Nat.mul_pos hj₀ hb₀) hJB
      have hh := ht j hj₀ (hj₁.trans hJs)
      have hl := ht b hb₀ (hb₁.trans hJs)
      have hw' := hw j b
      calc
        _ ≤ (a.natAbs : ℝ)*(j.gcd b : ℝ)*((K : ℝ)*((j*b).divisors.card : ℝ))*
            ((H : ℝ)*(j.divisors.card : ℝ))*((H : ℝ)*(b.divisors.card : ℝ))*w j b :=
          mul_le_mul_of_nonneg_right (determinant_fiber a ha K H j b hj₀ hb₀) hw'
        _ ≤ (a.natAbs : ℝ)*(j.gcd b : ℝ)*(K*T)*(H*T)*(H*T)*w j b := by gcongr
        _ = _ := by ring
    _ = _ := by simp only [mul_sum]

/-- For a fixed nonzero shift the positive and negative half-powers of z
cost three and one powers of J respectively. The square's proportional
diagonal is included. -/
theorem gcd_weighted_means (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ K H J : ℕ, 0 < K → 0 < H → 0 < J →
      (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)*
        sqrt (indexZ i : ℝ)) ≤ A*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ)^3 ∧
      (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)/
        sqrt (indexZ i : ℝ)) ≤ A*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ) := by
  obtain ⟨C,hC,hscale⟩ := denominator_divisor_envelope hε
  have ha' : 0 < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  refine ⟨2*(a.natAbs : ℝ)*C^5,by positivity,?_⟩
  intro K H J hK hH hJ
  obtain ⟨T,hT,ht,hlog,hTK⟩ := hscale J hJ
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  have hcoef : 0 ≤ (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3 := by positivity
  obtain ⟨hp,hm⟩ := denominator_weight_bounds J T hJ hT
    (fun n hn => ht n (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hJs)) hlog
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hKH : (1 : ℝ) ≤ K*(H : ℝ) := hH'.trans (le_mul_of_one_le_left (Nat.cast_nonneg H) hK')
  have hwide : (J : ℝ)^ε ≤ (2+(K : ℝ)*H*J)^ε := by
    apply rpow_le_rpow hJ₀ _ hε.le
    have hm' := le_mul_of_one_le_left hJ₀ hKH
    linarith
  have hfinish (p : ℕ) :
      (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3*(2*T^2*(J : ℝ)^p) ≤
      (2*(a.natAbs : ℝ)*C^5)*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ)^p := by
    calc
      _ = 2*(a.natAbs : ℝ)*T^5*K*(H : ℝ)^2*(J : ℝ)^p := by ring
      _ = (2*(a.natAbs : ℝ)*C^5)*(J : ℝ)^ε*K*(H : ℝ)^2*(J : ℝ)^p := by rw [hTK]; ring
      _ ≤ _ := by gcongr
  constructor
  · exact (determinant_carrier_weight a ha K H J hT₀ hJ ht
      (fun j b => sqrt ((j*b : ℕ) : ℝ)) (fun _ _ => sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hp hcoef).trans (hfinish 3))
  · have h := (determinant_carrier_weight a ha K H J hT₀ hJ ht
      (fun j b => 1/sqrt ((j*b : ℕ) : ℝ)) (fun _ _ => by positivity))
    simpa only [indexZ,one_div,div_eq_mul_inv,one_mul,pow_one] using
      h.trans ((mul_le_mul_of_nonneg_left (by simpa only [one_div,div_eq_mul_inv,one_mul] using hm)
        hcoef).trans (by simpa only [pow_one] using hfinish 1))

#print axioms determinant_carrier_weight
#print axioms gcd_weighted_means

end TwinH2.BFISection8
