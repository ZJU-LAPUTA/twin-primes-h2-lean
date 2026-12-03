import H2LinnikCRT

/-! Counting near-diagonal, nonzero shifts in the physical common-modulus
correlation. All finite bounds allow an arbitrary set of short primes. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical

namespace TwinH2.Linnik

private theorem filtered_sum_le {α : Type*} (A : Finset α) (p : α → Prop) [DecidablePred p]
    (F : α → ℕ) (K : ℕ) (hle : ∀ x ∈ A, F x ≤ K)
    (hz : ∀ x ∈ A, ¬ p x → F x = 0) :
    ∑ x ∈ A, F x ≤ (A.filter p).card*K := by
  calc
    _ ≤ ∑ x ∈ A, if p x then K else 0 := by
      apply sum_le_sum; intro x hx
      split_ifs with h
      · exact hle x hx
      · exact (hz x hx h).le
    _ = _ := by rw [← sum_filter]; simp

private theorem divisor_supported_sum (A : Finset ℕ) (y K : ℕ) (hy : y ≠ 0)
    (F : ℕ → ℕ) (hle : ∀ d ∈ A, F d ≤ K) (hz : ∀ d ∈ A, ¬ d ∣ y → F d = 0) :
    ∑ d ∈ A, F d ≤ y.divisors.card*K := by
  apply (filtered_sum_le A (fun d => d ∣ y) F K hle hz).trans
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hy⟩

private def upperBandResidues (P : Finset ℕ) (n B d : ℕ) : Finset ℕ :=
  P.filter (fun k => n ≤ k ∧ k ≤ n+B ∧ Nat.ModEq d n k)

private theorem upperBandResidues_card (P : Finset ℕ) (n B : ℕ)
    {d : ℕ} (_hd : 0 < d) : (upperBandResidues P n B d).card ≤ B/d+1 := by
  let J := upperBandResidues P n B d
  have member (k : ℕ) (hk : k ∈ J) : n ≤ k ∧ k ≤ n+B ∧ d ∣ k-n :=
    let hm := (mem_filter.mp hk).2
    ⟨hm.1,hm.2.1,hm.2.2.dvd'⟩
  have inj : Set.InjOn (fun k : ℕ => (k-n)/d) J := by
    intro i hi j hj he
    have h₁ := member i hi
    have h₂ := member j hj
    have he' : (i-n)/d=(j-n)/d := he
    have hsame := congrArg (fun x : ℕ => d*x) he'
    simp only [Nat.mul_div_cancel' h₁.2.2,Nat.mul_div_cancel' h₂.2.2] at hsame
    omega
  have sub : J.image (fun k => (k-n)/d) ⊆ range (B/d+1) := by
    intro h hh
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    have hm := member k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  calc
    _ = (J.image (fun k => (k-n)/d)).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans_eq (card_range _)

/-- The large factors may have an arbitrary designated common divisor t.
For one fixed q,t,u, this counts every allowed second short variable and
second modulus factor v before any appeal to an exponential sum. -/
def upperBandResidueRows (P U : Finset ℕ) (m n B q t u : ℕ) : ℕ :=
  ∑ k ∈ P, ∑ v ∈ U, if (q*t).Coprime 2 ∧ n ≤ k ∧ k ≤ n+B ∧
    Nat.ModEq ((q*t)*u) (m*n) 2 ∧ Nat.ModEq ((q*t)*v) (m*k) 2
    then q else 0

theorem upperBandResidueRows_le (P U : Finset ℕ) (m n B T : ℕ)
    (q t u : ℕ) (hq : 0 < q) (ht : 0 < t)
    (hP : ∀ k ∈ P, 2 < m*k ∧ (m*k-2).divisors.card ≤ T) :
    upperBandResidueRows P U m n B q t u ≤ (q+B/t)*T := by
  let J := upperBandResidues P n B (q*t)
  let F := fun k => ∑ v ∈ U, if (q*t).Coprime 2 ∧ n ≤ k ∧ k ≤ n+B ∧
    Nat.ModEq ((q*t)*u) (m*n) 2 ∧ Nat.ModEq ((q*t)*v) (m*k) 2 then q else 0
  have hpoint (k : ℕ) (hk : k ∈ P) : F k ≤ T*q := by
    have hkP := hP k hk
    apply (divisor_supported_sum U (m*k-2) q (by omega) _ ?_ ?_).trans
    · exact Nat.mul_le_mul_right q hkP.2
    · intro v _; split_ifs <;> omega
    · intro v _ h
      apply if_neg
      intro hv
      exact h ((dvd_mul_left v (q*t)).trans hv.2.2.2.2.symm.dvd')
  have hzero (k : ℕ) (hk : k ∈ P) (hj : k ∉ J) : F k = 0 := by
    apply sum_eq_zero; intro v _
    apply if_neg; intro h
    apply hj
    exact mem_filter.mpr ⟨hk,h.2.1,h.2.2.1,
      (TwinH2.Dispersion.common_small_modulus_congruence h.1 h.2.2.2.1 h.2.2.2.2).2⟩
  have hj : P.filter (fun k => k ∈ J) = J := by
    ext k
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have hcard := upperBandResidues_card P n B (Nat.mul_pos hq ht)
  have hsum := filtered_sum_le P (fun k => k ∈ J) F (T*q) hpoint hzero
  rw [hj] at hsum
  have hpay : q*(B/(q*t)) ≤ B/t := by
    rw [Nat.mul_comm q t,← Nat.div_div_eq_div_mul]
    apply Nat.mul_div_le
  calc
    _ ≤ _ := hsum
    _ ≤ (B/(q*t)+1)*(T*q) := Nat.mul_le_mul_right _ hcard
    _ = (q+q*(B/(q*t)))*T := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left hpay q)

/-- Summing q and the first large factor uses only actual divisors of mn−2.
The common factor t is fixed here. The bound is uniform over both carriers. -/
theorem upperBandResidue_sum_le (P U V : Finset ℕ) (R m n B T : ℕ)
    {t : ℕ} (ht : 0 < t) (hn : 2 < m*n)
    (hP : ∀ k ∈ P, 2 < m*k ∧ (m*k-2).divisors.card ≤ T) :
    (∑ q ∈ Icc 1 R, ∑ u ∈ U, upperBandResidueRows P V m n B q t u) ≤
      (m*n-2).divisors.card^2*((R+B/t)*T) := by
  let y := m*n-2
  have hy : y ≠ 0 := by dsimp [y]; omega
  have hz₁ (q u : ℕ) (h : ¬ ((q*t)*u) ∣ y) :
      upperBandResidueRows P V m n B q t u=0 := by
    apply sum_eq_zero; intro k _
    apply sum_eq_zero; intro v _
    exact if_neg fun hc => h hc.2.2.2.1.symm.dvd'
  let K := (R+B/t)*T
  have hone (q : ℕ) (hq : q ∈ Icc 1 R) :
      (∑ u ∈ U, upperBandResidueRows P V m n B q t u) ≤ y.divisors.card*K := by
    apply divisor_supported_sum U y K hy
    · intro u _
      exact (upperBandResidueRows_le P V m n B T q t u (mem_Icc.mp hq).1 ht hP).trans
        (Nat.mul_le_mul_right T (Nat.add_le_add_right (mem_Icc.mp hq).2 _))
    · intro u _ hu
      exact hz₁ q u (fun he => hu ((dvd_mul_left u (q*t)).trans he))
  calc
    _ ≤ y.divisors.card*(y.divisors.card*K) := by
      apply divisor_supported_sum _ y _ hy _ hone
      intro q _ hq
      apply sum_eq_zero
      intro u _
      exact hz₁ q u (fun he =>
        hq (((dvd_mul_right q t).trans (dvd_mul_right (q*t) u)).trans he))
    _ = _ := by dsimp [y,K]; ring


/-- Number of strictly positive shifts in one congruence class. -/
theorem strictBandResidues_card (P : Finset ℕ) (n B d : ℕ) (hd : 0 < d) :
    (P.filter (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq d n k)).card ≤ B/d := by
  let J := P.filter (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq d n k)
  have member (k : ℕ) (hk : k ∈ J) : n < k ∧ k ≤ n+B ∧ d ∣ k-n :=
    let hh := (mem_filter.mp hk).2
    ⟨hh.1,hh.2.1,hh.2.2.dvd'⟩
  have inj : Set.InjOn (fun k : ℕ => (k-n)/d) J := by
    intro i hi j hj he
    have h₁ := member i hi
    have h₂ := member j hj
    have he' : (i-n)/d=(j-n)/d := he
    have hsame := congrArg (fun x : ℕ => d*x) he'
    simp only [Nat.mul_div_cancel' h₁.2.2,Nat.mul_div_cancel' h₂.2.2] at hsame
    omega
  have sub : J.image (fun k => (k-n)/d) ⊆ Icc 1 (B/d) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have hm := member k hk
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2.2) hd,
      Nat.div_le_div_right (by omega)⟩
  calc
    _ = (J.image (fun k => (k-n)/d)).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans_eq (by simp)

/-- A positive short shift, with the actual gcd of the two large factors. -/
def strictBandResidueAtom (m n B G q r s k : ℕ) : ℕ :=
  if (q*r).Coprime 2 ∧ G ≤ r.gcd s ∧ n < k ∧ k ≤ n+B ∧
      Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*k) 2 then q else 0

private def factorBandAtom (m n B G q r t k s : ℕ) : ℕ :=
  if (q*r).Coprime 2 ∧ G ≤ t ∧ t ∣ r ∧ t ∣ s ∧ n < k ∧ k ≤ n+B ∧
      Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*k) 2 then q else 0

private theorem factorBand_rows (P U : Finset ℕ) (m n B G T q r t : ℕ)
    (hq : 0 < q) (hG : 0 < G)
    (hP : ∀ k ∈ P, 2 < m*k ∧ (m*k-2).divisors.card ≤ T) :
    (∑ k ∈ P, ∑ s ∈ U, factorBandAtom m n B G q r t k s) ≤ (B/G)*T := by
  let F := fun k => ∑ s ∈ U, factorBandAtom m n B G q r t k s
  by_cases hGt : G ≤ t
  · have ht : 0 < t := lt_of_lt_of_le hG hGt
    have hpoint (k : ℕ) (hk : k ∈ P) : F k ≤ T*q := by
      have hkP := hP k hk
      apply (divisor_supported_sum U (m*k-2) q (by omega) _ ?_ ?_).trans
      · exact Nat.mul_le_mul_right q hkP.2
      · intro s _; unfold factorBandAtom; split_ifs <;> omega
      · intro s _ hnd
        unfold factorBandAtom
        apply if_neg
        rintro ⟨_,_,_,_,_,_,_,h₂⟩
        exact hnd ((dvd_mul_left s q).trans h₂.symm.dvd')
    have hzero (k : ℕ) (_hk : k ∈ P)
        (hj : ¬ (n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*t) n k)) : F k = 0 := by
      apply sum_eq_zero; intro s _
      unfold factorBandAtom
      apply if_neg
      rintro ⟨ho,_,hr,hs,hl,hu,h₁,h₂⟩
      have hdr := Nat.mul_dvd_mul_left q hr
      have hds := Nat.mul_dvd_mul_left q hs
      have ha : Nat.ModEq ((q*t)*1) (m*n) 2 := by simpa using h₁.of_dvd hdr
      have hb : Nat.ModEq ((q*t)*1) (m*k) 2 := by simpa using h₂.of_dvd hds
      exact hj ⟨hl,hu,(TwinH2.Dispersion.common_small_modulus_congruence
        (ho.of_dvd_left hdr) ha hb).2⟩
    have hsum := filtered_sum_le P (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*t) n k)
      F (T*q) hpoint hzero
    have hcard := strictBandResidues_card P n B (q*t) (Nat.mul_pos hq ht)
    have hpay : q*(B/(q*t)) ≤ B/G := by
      apply le_trans _ (Nat.div_le_div_left hGt hG)
      rw [Nat.mul_comm q t,← Nat.div_div_eq_div_mul]
      apply Nat.mul_div_le
    calc
      _ ≤ _ := hsum
      _ ≤ (B/(q*t))*(T*q) := Nat.mul_le_mul_right _ hcard
      _ = (q*(B/(q*t)))*T := by ring
      _ ≤ _ := Nat.mul_le_mul_right T hpay
  · have hz : ∀ k s, factorBandAtom m n B G q r t k s = 0 := by
      intro k s
      unfold factorBandAtom
      exact if_neg fun h => hGt h.2.1
    simp [hz]

/-- The strictly positive off-diagonal has no endpoint cost R. Both
original modulus factors appear, and the common factor is their exact gcd. -/
theorem strictBandResidue_sum_le (P U : Finset ℕ) (R m n B G T : ℕ)
    (hG : 0 < G) (hn : 2 < m*n)
    (hP : ∀ k ∈ P, 2 < m*k ∧ (m*k-2).divisors.card ≤ T) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ U, ∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k)
      ≤ (m*n-2).divisors.card^3 * ((B/G)*T) := by
  let y := m*n-2
  have hy : y ≠ 0 := by dsimp [y]; omega
  let K := (B/G)*T
  let A := fun q r t k s => factorBandAtom m n B G q r t k s
  have hbig (q r k s : ℕ) : strictBandResidueAtom m n B G q r s k ≤
      ∑ t ∈ y.divisors, A q r t k s := by
    unfold strictBandResidueAtom
    split_ifs with hc
    · obtain ⟨ho,hG',hl,hu,h₁,h₂⟩ := hc
      have hr : r ∣ y := (dvd_mul_left r q).trans h₁.symm.dvd'
      have ht := Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left r s).trans hr,hy⟩
      have hA : A q r (r.gcd s) k s = q := if_pos
        ⟨ho,hG',Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _,hl,hu,h₁,h₂⟩
      calc
        q = A q r (r.gcd s) k s := hA.symm
        _ ≤ _ := single_le_sum (s := y.divisors) (f := fun t => A q r t k s)
          (fun _ _ => Nat.zero_le _) ht
    · exact Nat.zero_le _
  have hrow (q r : ℕ) (hq : 0 < q) :
      (∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k) ≤ y.divisors.card*K := by
    calc
      _ ≤ ∑ k ∈ P, ∑ s ∈ U, ∑ t ∈ y.divisors, A q r t k s :=
        sum_le_sum fun k _ => sum_le_sum fun s _ => hbig q r k s
      _ = ∑ t ∈ y.divisors, ∑ k ∈ P, ∑ s ∈ U, A q r t k s := by
        calc
          _ = ∑ k ∈ P, ∑ t ∈ y.divisors, ∑ s ∈ U, A q r t k s :=
            sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm
      _ ≤ ∑ _t ∈ y.divisors, K := sum_le_sum fun t _ => factorBand_rows P U m n B G T q r t hq hG hP
      _ = _ := by simp
  have hz (q r : ℕ) (hd : ¬ q*r ∣ y) :
      (∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k) = 0 := by
    apply sum_eq_zero; intro k _
    apply sum_eq_zero; intro s _
    unfold strictBandResidueAtom
    exact if_neg fun hc => hd hc.2.2.2.2.1.symm.dvd'
  have hfirst (q : ℕ) (hq : q ∈ Icc 1 R) :
      (∑ r ∈ U, ∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k)
        ≤ y.divisors.card*(y.divisors.card*K) :=
    divisor_supported_sum U y _ hy _ (fun r _ => hrow q r (mem_Icc.mp hq).1)
      (fun r _ hr => hz q r (fun hd => hr ((dvd_mul_left r q).trans hd)))
  calc
    _ ≤ y.divisors.card*(y.divisors.card*(y.divisors.card*K)) := by
      apply divisor_supported_sum _ y _ hy _ hfirst
      intro q _ hq
      exact sum_eq_zero fun r _ => hz q r (fun hd => hq ((dvd_mul_right q r).trans hd))
    _ = _ := by dsimp [y,K]; ring

#print axioms strictBandResidues_card
#print axioms strictBandResidue_sum_le
#print axioms upperBandResidueRows_le
#print axioms upperBandResidue_sum_le

end TwinH2.Linnik
