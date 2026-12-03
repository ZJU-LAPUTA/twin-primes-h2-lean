import TwinH2Shells
import TwinH2BoxGeometry

/-! The exact H2 shell mass as a sliding-box integral and its upper bound by prime box counts. -/

open Finset Real MeasureTheory Set Filter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace TwinH2.BoxSum

def Witness (p : ℕ) (t : Triple) : Prop :=
  t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 < t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
  p+2 = tripleProduct t ∧ p < t.1^10 ∧ t.1^5 ≤ p^2 ∧ p^2 < t.2.1^5

theorem orderedShift_has_witness {p : ℕ} (hp : OrderedShift p) : ∃ t, Witness p t := by
  obtain ⟨_, a,b,c, ha,hb,hc,hab,hbc,hprod,hr,ha5,hb5⟩ := hp
  exact ⟨(a,b,c),ha,hb,hc,hab,hbc,hprod,hr,ha5,hb5⟩

/-- Each witness is the sorted prime factor list, including repeated prime factors. -/
theorem witness_factorList {p : ℕ} {t : Triple} (h : Witness p t) :
    [t.1,t.2.1,t.2.2] = (p+2).primeFactorsList := by
  obtain ⟨ha,hb,hc,hab,hbc,hprod,_⟩ := h
  have hperm : ([t.1,t.2.1,t.2.2] : List ℕ).Perm (p+2).primeFactorsList :=
    Nat.primeFactorsList_unique (by simpa [tripleProduct,mul_assoc] using hprod.symm)
      (by intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl <;> assumption)
  have hs : ([t.1,t.2.1,t.2.2] : List ℕ).Pairwise (· ≤ ·) := by
    simp [List.pairwise_cons, hab.le, hbc, hab.le.trans hbc]
  exact hperm.eq_of_pairwise' hs (Nat.primeFactorsList_sorted (p+2)).pairwise

theorem witness_unique {p : ℕ} {t v : Triple} (ht : Witness p t) (hv : Witness p v) :
    t = v := by
  have h := (witness_factorList ht).trans (witness_factorList hv).symm
  simp only [List.cons.injEq, and_true] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

noncomputable def chosenTriple (p : ℕ) : Triple := by
  classical
  exact if h : ∃ t, Witness p t then h.choose else (1,1,1)

theorem chosenTriple_spec {p : ℕ} (hp : OrderedShift p) : Witness p (chosenTriple p) := by
  classical
  have h := orderedShift_has_witness hp
  simpa [chosenTriple, h] using h.choose_spec

noncomputable def shellPrimes (E X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc E X).filter (fun p => 32 ≤ p ∧ OrderedShift p)

noncomputable def halfWeight (p : ℕ) : ℝ := log (p : ℝ)/(p : ℝ) * (1/2)

theorem mass_sub_eq_sum {E X : ℕ} (hEX : E ≤ X) :
    mass X - mass E = ∑ p ∈ shellPrimes E X, halfWeight p := by
  classical
  let S := fun N => (Finset.Icc 32 N).filter OrderedShift
  have hsub : S E ⊆ S X := by
    intro p hp
    obtain ⟨⟨h32,hE⟩,ho⟩ := (Finset.mem_filter.mp hp).imp_left Finset.mem_Icc.mp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h32,hE.trans hEX⟩,ho⟩
  have hdiff : S X \ S E = shellPrimes E X := by
    ext p
    simp only [S,shellPrimes,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_Icc,Finset.mem_Ioc]
    by_cases ho : OrderedShift p <;> simp [ho] <;> omega
  have hs := Finset.sum_sdiff (f := halfWeight) hsub
  rw [hdiff] at hs
  change (∑ p ∈ S X, halfWeight p) - (∑ p ∈ S E, halfWeight p) = _
  linarith only [hs]

def InBox (t : Triple) (u : Parameters) : Prop :=
  u.1 ∈ Set.Ico ((t.1 : ℝ)/2) t.1 ∧
  u.2.1 ∈ Set.Ico ((t.2.1 : ℝ)/2) t.2.1 ∧
  u.2.2 ∈ Set.Ico ((t.2.2 : ℝ)/2) t.2.2

noncomputable def boxDensity (u : Parameters) : ℝ :=
  (u.1^2)⁻¹ * ((u.2.1^2)⁻¹ * (u.2.2^2)⁻¹)

theorem tupleKernel_eq_indicator (t : Triple) (u : Parameters) :
    tupleKernel t u = if InBox t u then boxDensity u else 0 := by
  classical
  by_cases ha : u.1 ∈ Set.Ico ((t.1 : ℝ)/2) t.1 <;>
    by_cases hb : u.2.1 ∈ Set.Ico ((t.2.1 : ℝ)/2) t.2.1 <;>
    by_cases hc : u.2.2 ∈ Set.Ico ((t.2.2 : ℝ)/2) t.2.2 <;>
    simp [tupleKernel, dyadicKernel, InBox, boxDensity, ha,hb,hc]

noncomputable def adjustedWeight (p : ℕ) : ℝ := halfWeight p * ((p+2 : ℕ) : ℝ)

noncomputable def localProfile (E X : ℕ) (u : Parameters) : ℝ :=
  ∑ p ∈ shellPrimes E X, adjustedWeight p * tupleKernel (chosenTriple p) u

private theorem shellPrime_ordered {E X p : ℕ} (hp : p ∈ shellPrimes E X) : OrderedShift p :=
  (Finset.mem_filter.mp hp).2.2

theorem localProfile_integrable (E X : ℕ) : Integrable (localProfile E X) boxMeasure := by
  apply integrable_finsetSum
  intro p hp
  obtain ⟨ha,hb,hc,_⟩ := chosenTriple_spec (shellPrime_ordered hp)
  exact (tupleKernel_integrable ha.pos hb.pos hc.pos).const_mul _

theorem mass_sub_eq_box_integral {E X : ℕ} (hEX : E ≤ X) :
    mass X - mass E = ∫ u, localProfile E X u ∂boxMeasure := by
  classical
  rw [mass_sub_eq_sum hEX]
  unfold localProfile
  rw [MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨ha,hb,hc,_,_,hprod,_⟩ := chosenTriple_spec (shellPrime_ordered hp)
    have he : (((chosenTriple p).1 : ℝ)*(chosenTriple p).2.1*(chosenTriple p).2.2) =
        ((p+2 : ℕ) : ℝ) := by exact_mod_cast hprod.symm
    rw [integral_const_mul, integral_tupleKernel ha.pos hb.pos hc.pos, he]
    unfold adjustedWeight
    rw [mul_assoc, mul_inv_cancel₀ (by positivity : ((p+2 : ℕ) : ℝ) ≠ 0), mul_one]
  · intro p hp
    obtain ⟨ha,hb,hc,_⟩ := chosenTriple_spec (shellPrime_ordered hp)
    exact (tupleKernel_integrable ha.pos hb.pos hc.pos).const_mul _

/-- The post-sieve count of all ordered prime triples in the box with prime product minus two. -/
noncomputable def shiftedPrimeBox (u : Parameters) : Finset Triple := by
  classical
  exact ((boxPrimes u.1).product ((boxPrimes u.2.1).product (boxPrimes u.2.2))).filter
    (fun t => Nat.Prime (tripleProduct t-2))

theorem shiftedPrimeBox_at_scale (Y a b c : ℝ) :
    shiftedPrimeBox (Y^a,Y^b,Y^c) =
      (boxTriples Y a b c).filter (fun t => Nat.Prime (tripleProduct t-2)) := rfl

theorem boxPrimes_of_mem_interval {q : ℕ} {u : ℝ} (hq : q.Prime)
    (hu : u ∈ Set.Ico ((q : ℝ)/2) q) : q ∈ boxPrimes u := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hq.one_le,?_⟩, hu.2, hq⟩
  apply (Nat.le_floor_iff (by linarith [hu.1, (Nat.cast_nonneg q : (0 : ℝ) ≤ q)] : 0 ≤ 2*u)).2
  linarith [hu.1]

noncomputable def activePrimes (E X : ℕ) (u : Parameters) : Finset ℕ := by
  classical
  exact (shellPrimes E X).filter (fun p => InBox (chosenTriple p) u)

/-- There is a direct injection; tuples with equal middle and largest primes are covered once. -/
theorem active_card_le (E X : ℕ) (u : Parameters) :
    (activePrimes E X u).card ≤ (shiftedPrimeBox u).card := by
  classical
  apply Finset.card_le_card_of_injOn chosenTriple
  · intro p hp
    obtain ⟨hsh,hb⟩ := Finset.mem_filter.mp hp
    have hOrdered := shellPrime_ordered hsh
    obtain ⟨ha,hb',hc,_,_,hprod,_⟩ := chosenTriple_spec hOrdered
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨boxPrimes_of_mem_interval ha hb.1,
      Finset.mem_product.mpr ⟨boxPrimes_of_mem_interval hb' hb.2.1,
        boxPrimes_of_mem_interval hc hb.2.2⟩⟩, ?_⟩
    simpa [← hprod] using hOrdered.1
  · intro p hp r hr he
    have hp' := (chosenTriple_spec (shellPrime_ordered (Finset.mem_filter.mp hp).1)).2.2.2.2.2.1
    have hr' := (chosenTriple_spec (shellPrime_ordered (Finset.mem_filter.mp hr).1)).2.2.2.2.2.1
    rw [he] at hp'
    omega

noncomputable def boxScale (u : Parameters) : ℝ := u.1*u.2.1*u.2.2

/-- The three exponent inequalities are the thickened angular sector before taking logarithms. -/
def InShellWindow (E X : ℕ) (u : Parameters) : Prop :=
  1 ≤ u.1 ∧ 1 ≤ u.2.1 ∧ 1 ≤ u.2.2 ∧
  (E : ℝ) < 8*boxScale u ∧ boxScale u ≤ (X : ℝ)+2 ∧
  boxScale u/2 < (2*u.1)^10 ∧ (boxScale u/2)^2 < (2*u.2.1)^5 ∧ u.2.1 ≤ 2*u.2.2

private theorem active_bounds {E X p : ℕ} {u : Parameters} (hp : p ∈ activePrimes E X u) :
    InShellWindow E X u ∧ ((p+2 : ℕ) : ℝ) ≤ 8*boxScale u := by
  obtain ⟨hsh,hbox⟩ := Finset.mem_filter.mp hp
  have ⟨hEX, h32, hord⟩ := Finset.mem_filter.mp hsh
  obtain ⟨hE,hX⟩ := Finset.mem_Ioc.mp hEX
  let t := chosenTriple p
  obtain ⟨ha,hb,hc,_,hbc,hprod,hr,_,h5⟩ := chosenTriple_spec hord
  obtain ⟨⟨haL,haU⟩,⟨hbL,hbU⟩,⟨hcL,hcU⟩⟩ := hbox
  change (t.1 : ℝ)/2 ≤ u.1 at haL
  change (t.2.1 : ℝ)/2 ≤ u.2.1 at hbL
  change (t.2.2 : ℝ)/2 ≤ u.2.2 at hcL
  change u.1 < (t.1 : ℝ) at haU
  change u.2.1 < (t.2.1 : ℝ) at hbU
  change u.2.2 < (t.2.2 : ℝ) at hcU
  have ha2 : 2 ≤ (t.1 : ℝ) := by exact_mod_cast ha.two_le
  have hb2 : 2 ≤ (t.2.1 : ℝ) := by exact_mod_cast hb.two_le
  have hc2 : 2 ≤ (t.2.2 : ℝ) := by exact_mod_cast hc.two_le
  have hu1 : 1 ≤ u.1 := by linarith
  have hu2 : 1 ≤ u.2.1 := by linarith
  have hu3 : 1 ≤ u.2.2 := by linarith
  have hu10 : 0 ≤ u.1 := by linarith
  have hu20 : 0 ≤ u.2.1 := by linarith
  have hu30 : 0 ≤ u.2.2 := by linarith
  have hpr : (p : ℝ)+2 = (t.1 : ℝ)*t.2.1*t.2.2 := by exact_mod_cast hprod
  have hlow : boxScale u ≤ (p : ℝ)+2 := by
    rw [hpr]
    unfold boxScale
    gcongr
  have hab : (t.1 : ℝ) ≤ 2*u.1 := by linarith
  have hbb : (t.2.1 : ℝ) ≤ 2*u.2.1 := by linarith
  have hcb : (t.2.2 : ℝ) ≤ 2*u.2.2 := by linarith
  have hupp : (p : ℝ)+2 ≤ 8*boxScale u := by
    rw [hpr, show 8*boxScale u = (2*u.1)*(2*u.2.1)*(2*u.2.2) by unfold boxScale; ring]
    gcongr
  have hp32 : 32 ≤ (p : ℝ) := by exact_mod_cast h32
  have he' : (E : ℝ) < p := by exact_mod_cast hE
  have hx' : (p : ℝ) ≤ X := by exact_mod_cast hX
  have hr' : (p : ℝ) < (t.1 : ℝ)^10 := by exact_mod_cast hr
  have h5' : (p : ℝ)^2 < (t.2.1 : ℝ)^5 := by exact_mod_cast h5
  have hbc' : (t.2.1 : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast hbc
  have hy : 0 ≤ boxScale u := by unfold boxScale; positivity
  have hy2 : boxScale u/2 ≤ (p : ℝ) := by linarith
  refine ⟨⟨hu1,hu2,hu3,by linarith,by linarith,?_,?_,by linarith⟩, ?_⟩
  · exact hy2.trans_lt (hr'.trans_le (by gcongr))
  · calc
      (boxScale u/2)^2 ≤ (p : ℝ)^2 := by gcongr
      _ < (t.2.1 : ℝ)^5 := h5'
      _ ≤ (2*u.2.1)^5 := by gcongr
  · simpa using hupp

noncomputable def weightCap (E : ℕ) (u : Parameters) : ℝ :=
  max 0 ((1+2/(E : ℝ)) * log (8*boxScale u) / 2)

private theorem adjustedWeight_le_cap {E X p : ℕ} {u : Parameters} (hE0 : 0 < E)
    (hp : p ∈ activePrimes E X u) : adjustedWeight p ≤ weightCap E u := by
  have hsh := (Finset.mem_filter.mp hp).1
  obtain ⟨hEX,h32,_⟩ := Finset.mem_filter.mp hsh
  have hE : (E : ℝ) < p := by exact_mod_cast (Finset.mem_Ioc.mp hEX).1
  have hEr : 0 < (E : ℝ) := by exact_mod_cast hE0
  have hpr : 0 < (p : ℝ) := hEr.trans hE
  have h32' : 32 ≤ (p : ℝ) := by exact_mod_cast h32
  have hS := (active_bounds hp).2
  push_cast at hS
  have hlog := Real.log_le_log hpr (by linarith : (p : ℝ) ≤ 8*boxScale u)
  have hdiv : (2:ℝ)/p ≤ 2/E := by gcongr
  calc
    adjustedWeight p = (1+2/(p : ℝ))*log (p : ℝ)/2 := by
      unfold adjustedWeight halfWeight
      push_cast
      field_simp [hpr.ne']
    _ ≤ (1+2/(E : ℝ))*log (8*boxScale u)/2 := by
      have hpLog := Real.log_nonneg (by linarith : 1 ≤ (p : ℝ))
      gcongr
    _ ≤ weightCap E u := le_max_right _ _

noncomputable def windowMajorant (E X : ℕ) (M : Parameters → ℝ) (u : Parameters) : ℝ :=
  if InShellWindow E X u then (weightCap E u * boxDensity u) * M u else 0

private theorem localProfile_active (E X : ℕ) (u : Parameters) :
    localProfile E X u = ∑ p ∈ activePrimes E X u, adjustedWeight p * boxDensity u := by
  classical
  unfold localProfile activePrimes
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [tupleKernel_eq_indicator]
  by_cases h : InBox (chosenTriple p) u <;> simp [h]

theorem localProfile_le_box_majorant {E X : ℕ} (hE : 0 < E) (u : Parameters)
    (M : Parameters → ℝ)
    (hM : InShellWindow E X u → ((shiftedPrimeBox u).card : ℝ) ≤ M u) :
    localProfile E X u ≤ windowMajorant E X M u := by
  classical
  rw [localProfile_active]
  unfold windowMajorant
  split_ifs with hw
  · have hd : 0 ≤ boxDensity u := by unfold boxDensity; positivity
    have hc : 0 ≤ weightCap E u := le_max_left _ _
    calc
      _ ≤ ∑ _p ∈ activePrimes E X u, weightCap E u * boxDensity u := by
        exact Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (adjustedWeight_le_cap hE hp) hd)
      _ = (weightCap E u * boxDensity u) * ((activePrimes E X u).card : ℝ) := by
        simp [mul_comm, nsmul_eq_mul]
      _ ≤ (weightCap E u * boxDensity u) * M u := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hd)
        exact (show ((activePrimes E X u).card : ℝ) ≤ (shiftedPrimeBox u).card by
          exact_mod_cast active_card_le E X u).trans (hM hw)
  · have hempty : activePrimes E X u = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun p hp => hw (active_bounds hp).1)
    simp [hempty]

/-- Finite shell reduction. The hypothesis on M is a pointwise count of all shifted primes
in one dyadic box; the other hypothesis is ordinary integrability of its explicit envelope. -/
theorem mass_sub_le_box_integral {E X : ℕ} (hE : 0 < E) (hEX : E ≤ X)
    (M : Parameters → ℝ)
    (hM : ∀ u, InShellWindow E X u → ((shiftedPrimeBox u).card : ℝ) ≤ M u)
    (hint : Integrable (windowMajorant E X M) boxMeasure) :
    mass X - mass E ≤ ∫ u, windowMajorant E X M u ∂boxMeasure := by
  rw [mass_sub_eq_box_integral hEX]
  exact integral_mono (localProfile_integrable E X) hint
    (fun u => localProfile_le_box_majorant hE u M (hM u))

end TwinH2.BoxSum
