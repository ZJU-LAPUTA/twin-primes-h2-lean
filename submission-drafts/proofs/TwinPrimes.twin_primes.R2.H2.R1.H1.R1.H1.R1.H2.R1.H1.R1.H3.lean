import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Exact change from divisors of an odd integer to residue classes, with the coefficient support preserved. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

private noncomputable def boxModuli (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)

private theorem supported_divisor_sum {Q : ℝ} {n : ℕ} {v : ℕ → ℝ} (hn0 : 0 < n)
    (hodd : n.Coprime 2) (hsupp : ∀ d : ℕ, d ∣ n → Q < (d:ℝ) → v d = 0) :
    (∑ d ∈ n.divisors, v d) = ∑ d ∈ boxModuli Q, if d ∣ n then v d else 0 := by
  classical
  let u : Finset ℕ := n.divisors.filter (fun d : ℕ => (d:ℝ) ≤ Q)
  have he : u = (boxModuli Q).filter (· ∣ n) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdivs,hQ⟩ := Finset.mem_filter.mp hd
      have hdvd := (Nat.mem_divisors.mp hdivs).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdivs, Nat.le_floor hQ⟩,
          Nat.Coprime.coprime_dvd_left hdvd hodd⟩, hdvd⟩
    · intro hd
      obtain ⟨hbox,hdiv⟩ := Finset.mem_filter.mp hd
      have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hbox).1
      have hQ : 0 ≤ Q := by
        by_contra! hnQ
        rw [Nat.floor_of_nonpos hnQ.le] at hd'
        omega
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn0.ne'⟩,
        (by exact_mod_cast hd'.2 : (d:ℝ) ≤ (⌊Q⌋₊ : ℕ)).trans (Nat.floor_le hQ)⟩
  calc
    _ = ∑ d ∈ u, v d := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hu'
      have hnq : Q < (d:ℝ) := by
        by_contra! hle
        exact hu' (Finset.mem_filter.mpr ⟨hd,hle⟩)
      exact hsupp d (Nat.mem_divisors.mp hd).1 hnq
    _ = _ := by rw [he, Finset.sum_filter]

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro I f hmin P Q hP hodd w hsupport
  have hv (d : ℕ) : I.filter (fun t => d ∣ f t-2) = I.filter (fun t => f t%d=2%d) := by
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨ht,hd⟩
      exact ⟨ht,((Nat.modEq_iff_dvd' (hmin t ht)).mpr hd).symm⟩
    · rintro ⟨ht,hd⟩
      exact ⟨ht,(Nat.modEq_iff_dvd' (hmin t ht)).mp hd.symm⟩
  simp_rw [hv]
  let E (d : ℕ) := (((I.filter (fun t => f t%d=2%d)).card):ℝ)-(I.card:ℝ)/d.totient
  rw [supported_divisor_sum (v:=fun d => (w d).re*E d) hP hodd (fun d _ hd => by simp [hsupport d hd])]
  apply sum_congr rfl
  intro d _
  by_cases h : d ∣ P <;> simp [h,E]
