import H2PPair
import H2PrimeMasks

/-! Exact identification of the original ordered-prime-box discrepancy with
the value convolution used in the character proof. No density approximation,
discarding of diagonal triples, or change of residue/main term is made. -/

open Filter Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions

namespace TwinH2.CharacterBilinear

theorem sum_setCoefficient_mul (S : Finset ℕ) (N : ℕ)
    (hS : S ⊆ Icc 1 N) (F : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, setCoefficient S n * F n) = ∑ n ∈ S, F n := by
  have hfilter : (Icc 1 N).filter (fun n => n ∈ S) = S := by
    ext n
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hS h,h⟩⟩
  simp only [setCoefficient,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,hfilter]

theorem prime_pair_times_box_sum {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M : ℕ) (hM : ⌊4*Y^(a+b)⌋₊ ≤ M) (F : ℕ → ℂ) :
    (∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 ⌊2*Y^c⌋₊,
      primePairCoefficient (Y^a) (Y^b) m *
        setCoefficient (TwinH2.boxPrimes (Y^c)) n * F (m*n)) =
      ∑ t ∈ TwinH2.boxTriples Y a b c, F (TwinH2.tripleProduct t) := by
  have hM' : ⌊4*(Y^a)*(Y^b)⌋₊ ≤ M := by
    rw [mul_assoc,← Real.rpow_add hY]
    exact hM
  have hS : TwinH2.boxPrimes (Y^c) ⊆ Icc 1 ⌊2*Y^c⌋₊ :=
    filter_subset _ _
  calc
    _ = ∑ m ∈ Icc 1 M, primePairCoefficient (Y^a) (Y^b) m *
        ∑ n ∈ Icc 1 ⌊2*Y^c⌋₊,
          setCoefficient (TwinH2.boxPrimes (Y^c)) n * F (m*n) := by
      simp only [mul_sum,mul_assoc]
    _ = ∑ p ∈ TwinH2.boxPrimes (Y^a), ∑ q ∈ TwinH2.boxPrimes (Y^b),
        ∑ n ∈ Icc 1 ⌊2*Y^c⌋₊,
          setCoefficient (TwinH2.boxPrimes (Y^c)) n * F (p*q*n) :=
      primePairCoefficient_sum (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg hY.le _)
        M hM' _
    _ = ∑ p ∈ TwinH2.boxPrimes (Y^a), ∑ q ∈ TwinH2.boxPrimes (Y^b),
        ∑ r ∈ TwinH2.boxPrimes (Y^c), F (p*q*r) := by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      exact sum_setCoefficient_mul _ _ hS _
    _ = _ := by
      simp only [TwinH2.boxTriples,TwinH2.tripleProduct]
      symm
      refine (Finset.sum_product' (TwinH2.boxPrimes (Y^a))
        ((TwinH2.boxPrimes (Y^b)).product (TwinH2.boxPrimes (Y^c)))
        (fun p qr => F (p*qr.1*qr.2))).trans ?_
      apply sum_congr rfl
      intro p hp
      exact Finset.sum_product' (TwinH2.boxPrimes (Y^b))
        (TwinH2.boxPrimes (Y^c)) (fun q r => F (p*q*r))

theorem box_residueCount_eq {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M d : ℕ) (hM : ⌊4*Y^(a+b)⌋₊ ≤ M) :
    residueCount (primePairCoefficient (Y^a) (Y^b))
      (setCoefficient (TwinH2.boxPrimes (Y^c))) M ⌊2*Y^c⌋₊ d 2 =
      (((TwinH2.boxTriples Y a b c).filter
        (fun t => TwinH2.tripleProduct t % d = 2 % d)).card : ℂ) := by
  have he := prime_pair_times_box_sum hY a b c M hM
    (fun n => if n % d = 2 % d then (1:ℂ) else 0)
  have hres (m n : ℕ) :
      ((2:ZMod d)=((m*n:ℕ):ZMod d)) ↔ m*n % d = 2 % d := by
    change (((2:ℕ):ZMod d)=((m*n:ℕ):ZMod d)) ↔ _
    rw [ZMod.natCast_eq_natCast_iff]
    exact eq_comm
  unfold residueCount
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 ⌊2*Y^c⌋₊,
        primePairCoefficient (Y^a) (Y^b) m *
        setCoefficient (TwinH2.boxPrimes (Y^c)) n *
          (if m*n % d = 2 % d then (1:ℂ) else 0) := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      simp only [hres]
      split_ifs <;> simp
    _ = ∑ t ∈ TwinH2.boxTriples Y a b c,
        if TwinH2.tripleProduct t % d = 2 % d then (1:ℂ) else 0 := he
    _ = _ := by rw [← sum_filter]; simp

theorem box_coprimeCount_eq {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M d : ℕ) (hM : ⌊4*Y^(a+b)⌋₊ ≤ M) :
    coprimeCount (primePairCoefficient (Y^a) (Y^b))
      (setCoefficient (TwinH2.boxPrimes (Y^c))) M ⌊2*Y^c⌋₊ d =
      (((TwinH2.boxTriples Y a b c).filter
        (fun t => (TwinH2.tripleProduct t).Coprime d)).card : ℂ) := by
  have he := prime_pair_times_box_sum hY a b c M hM
    (fun n => if n.Coprime d then (1:ℂ) else 0)
  unfold coprimeCount
  calc
    _ = ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 ⌊2*Y^c⌋₊,
        primePairCoefficient (Y^a) (Y^b) m *
        setCoefficient (TwinH2.boxPrimes (Y^c)) n *
          (if (m*n).Coprime d then (1:ℂ) else 0) := by
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro n hn
      split_ifs <;> simp
    _ = ∑ t ∈ TwinH2.boxTriples Y a b c,
        if (TwinH2.tripleProduct t).Coprime d then (1:ℂ) else 0 := he
    _ = _ := by rw [← sum_filter]; simp

/-- Literal equality for every modulus, before any coprime-target estimate. -/
theorem primeBoxDiscrepancy_eq_valueConvolutionDefect {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M d : ℕ) (hM : ⌊4*Y^(a+b)⌋₊ ≤ M) :
    TwinH2.primeBoxDiscrepancy Y a b c d =
      valueConvolutionDefect (primePairCoefficient (Y^a) (Y^b))
        (setCoefficient (TwinH2.boxPrimes (Y^c))) M ⌊2*Y^c⌋₊ d 2 := by
  rw [valueConvolutionDefect,box_residueCount_eq hY a b c M d hM,
    box_coprimeCount_eq hY a b c M d hM]
  rfl

/-- For the odd-modulus family of the original problem, residue 2 is a unit. -/
theorem primeBoxDiscrepancy_eq_unitDefect {Y : ℝ} (hY : 0 < Y)
    (a b c : ℝ) (M d : ℕ) (hM : ⌊4*Y^(a+b)⌋₊ ≤ M)
    (hd : Nat.Coprime 2 d) :
    TwinH2.primeBoxDiscrepancy Y a b c d =
      valueConvolutionDefect (primePairCoefficient (Y^a) (Y^b))
        (setCoefficient (TwinH2.boxPrimes (Y^c))) M ⌊2*Y^c⌋₊ d
        (ZMod.unitOfCoprime 2 hd) := by
  simpa only [ZMod.coe_unitOfCoprime,Nat.cast_ofNat] using
    primeBoxDiscrepancy_eq_valueConvolutionDefect hY a b c M d hM

#print axioms primeBoxDiscrepancy_eq_valueConvolutionDefect
#print axioms primeBoxDiscrepancy_eq_unitDefect

end TwinH2.CharacterBilinear
