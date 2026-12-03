import H2LinnikFiniteWindow

/-! A common hard frequency interval on each dyadic cell and full-gcd
class. It is independent of the two primes and of the inner modulus column.
Both physical smooth scales can use the same interval. -/

noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik

def bfiFrequencyHeight (U M Q R : ℝ) (t : ℕ) : ℕ :=
  ⌊U*Q^2*R/(M*t)⌋₊

private theorem crt_short_complex (k : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∀ μ : ℝ, 0<μ → ∀ d e p n : ℕ, 0<d → 0<e →
      ‖∑' h : ℤ, crtNonzeroFrequency μ d e p n h‖ ≤ A/(1+μ/(d.lcm e:ℝ))^k := by
  obtain ⟨A,hA,he⟩ := dyadic_nonzero_short_period k
  refine ⟨A,hA,fun μ hμ d e p n hd he' => ?_⟩
  have hp : 0<μ/(d.lcm e:ℝ) := div_pos hμ
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he'.ne')))
  by_cases hc : crtCompatible d e p n
  · simpa only [crtNonzeroFrequency,if_pos hc] using
      he _ hp ((productCRTResidue d e p n : ℝ)/(d.lcm e : ℝ))
  · simp only [crtNonzeroFrequency,if_neg hc,tsum_zero,norm_zero]
    positivity

private theorem truncation_zero (μ : ℝ) (d e p n : ℕ) :
    crtNonzeroTruncation μ d e p n 0=0 := by
  simp [crtNonzeroTruncation,crtNonzeroFrequency,dyadicCutoffPoissonRemainder]

theorem bfi_cell_period {r i j : ℕ} {R Q : ℝ} (hR : 0 ≤ R)
    (hr : (r:ℝ) ≤ 2*R) (hi : (i:ℝ) ≤ Q) (hj : (j:ℝ) ≤ Q) :
    (((r*i).lcm (r*j):ℕ):ℝ)*(i.gcd j:ℝ) ≤ 2*Q^2*R := by
  have h : ((r*i).lcm (r*j))*(i.gcd j) = r*(i*j) := by
    rw [Nat.lcm_mul_left,mul_assoc,mul_comm (i.lcm j),Nat.gcd_mul_lcm]
  have h' := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast at h'
  rw [h']
  have hQ := (Nat.cast_nonneg i).trans hi
  have hij : (i:ℝ)*j ≤ Q^2 := (mul_le_mul hi hj (Nat.cast_nonneg _) hQ).trans_eq (sq Q).symm
  apply (mul_le_mul hr hij (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by positivity)).trans_eq
  ring

/-- The full signed Fourier series can use a height depending only on the
dyadic scales and t. When the height is zero the whole nonzero series is
already rapidly decreasing. -/
theorem bfi_frequency_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U M μ Q R : ℝ}, 0 < U → 0 < M → M ≤ μ → 0 < R →
      ∀ {r i j : ℕ}, 0 < r → 0 < i → 0 < j → (r:ℝ) ≤ 2*R → (i:ℝ) ≤ Q → (j:ℝ) ≤ Q →
      ∀ p n : ℕ,
      ‖(∑' h : ℤ, crtNonzeroFrequency μ (r*i) (r*j) p n h) -
        crtNonzeroTruncation μ (r*i) (r*j) p n (bfiFrequencyHeight U M Q R (i.gcd j))‖
          ≤ C/(1+U/4)^k := by
  obtain ⟨A,hA,hs⟩ := crt_short_complex k
  obtain ⟨B,hB,hl⟩ := crtNonzero_truncation_uniform k
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro U M μ Q R hU hM hμ hR r i j hr hi hj hr' hi' hj' p n
  let t := i.gcd j
  let L : ℝ := (r*i).lcm (r*j)
  let z := U*Q^2*R/(M*t)
  let H := bfiFrequencyHeight U M Q R t
  have hd := Nat.mul_pos hr hi
  have he := Nat.mul_pos hr hj
  have ht : 0<(t:ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hi)
  have hL : 0<L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne'))
  have hμ' := hM.trans_le hμ
  have hperiod : L*t ≤ 2*Q^2*R := bfi_cell_period hR.le hr' hi' hj'
  have hz : 0 ≤ z := div_nonneg (by positivity) (mul_pos hM ht).le
  have hbase : U*L ≤ 2*M*z := by
    calc
      _ = U*(L*t)/t := by field_simp
      _ ≤ U*(2*Q^2*R)/t := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hperiod hU.le) ht.le
      _ = _ := by dsimp only [z]; field_simp
  have hf : z < (H:ℝ)+1 := Nat.lt_floor_add_one z
  have hmajor {K v : ℝ} (hK : 0 ≤ K) (hK' : K ≤ A+B) (hv : U/4 ≤ v) :
      K/(1+v)^k ≤ (A+B)/(1+U/4)^k := by
    exact (div_le_div_of_nonneg_left hK (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) k)).trans
      (div_le_div_of_nonneg_right hK' (by positivity))
  change ‖_ - crtNonzeroTruncation μ (r*i) (r*j) p n H‖ ≤ _
  by_cases h0 : H=0
  · rw [h0,truncation_zero,sub_zero]
    have hz1 : z ≤ 1 := by simpa only [h0,Nat.cast_zero,zero_add] using hf.le
    have hh : U/4 ≤ μ/L := by
      apply (le_div_iff₀ hL).mpr
      have hp := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ 2*M by positivity)
      linarith only [hbase,hp,hμ,hM]
    exact (hs μ hμ' _ _ p n hd he).trans (hmajor hA.le (by linarith) hh)
  · have hH : 1 ≤ (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hzH : z ≤ 2*H := by linarith only [hf,hH]
    have hh : U/4 ≤ (μ/L)*(H:ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hL).mpr
      have hp := mul_le_mul_of_nonneg_left hzH (show 0 ≤ 2*M by positivity)
      have hm := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg H)
      linarith only [hbase,hp,hm]
    exact (hl μ hμ' _ _ hd he p n H).trans (hmajor hB.le (by linarith) hh)

end TwinH2.Linnik

#print axioms TwinH2.Linnik.bfi_cell_period
#print axioms TwinH2.Linnik.bfi_frequency_error
