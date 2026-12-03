import H2LinnikInversePhase
import H2LinnikPoisson

/-! The common-modulus reciprocal phase on every compatible pair of
distinct short primes, including nonsquarefree carriers. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace TwinH2.Linnik

/-- A Bezout computation after dividing the two congruences by their
common modulus. The common modulus may share arbitrary factors with v. -/
theorem split_reciprocal_phase {Q u v n₁ n₂ : ℕ}
    (hQ : 0 < Q) (hu : 0 < u) (hv : 0 < v) (hn₁ : 0 < n₁)
    (hunit : (n₂*u).Coprime (n₁*v)) (b ell : ℤ)
    (h₁ : Int.ModEq (Q*u : ℕ) (b*n₁) 2)
    (h₂ : Int.ModEq (Q*v : ℕ) (b*n₂) 2)
    (hshift : (n₂ : ℤ)-n₁=(Q : ℤ)*ell) :
    (((b : ℝ)/((Q : ℝ)*u*v) : ℝ) : UnitAddCircle) =
      (((2 : ℝ)/((n₁ : ℝ)*Q*u*v) : ℝ) : UnitAddCircle) +
      (((-2 : ℝ)*(ell : ℝ)*(wPhaseInverse (n₂*u) (n₁*v) : ℝ)/
        ((n₁ : ℝ)*v) : ℝ) : UnitAddCircle) := by
  let C := wPhaseInverse (n₂*u) (n₁*v)
  have hC : Int.ModEq (n₁*v : ℕ) ((n₂ : ℤ)*u*C) 1 := by
    simpa only [Nat.cast_mul] using wPhaseInverse_spec hunit
  obtain ⟨j₁,hj₁⟩ := h₁.dvd
  obtain ⟨j₂,hj₂⟩ := h₂.dvd
  obtain ⟨k,hk⟩ := hC.dvd
  push_cast at hj₁ hj₂ hk
  have hscaled : (Q : ℤ)*((u : ℤ)*j₁-b*ell) = (Q : ℤ)*((v : ℤ)*j₂) := by
    linear_combination -hj₁ + hj₂ + b*hshift
  have hunscaled : (u : ℤ)*j₁-b*ell=(v : ℤ)*j₂ :=
    mul_left_cancel₀ (by exact_mod_cast hQ.ne' : (Q : ℤ) ≠ 0) hscaled
  have hlinear : (n₂ : ℤ)*u*j₁-2*ell=(n₁ : ℤ)*v*j₂ := by
    linear_combination (n₁ : ℤ)*hunscaled + ell * (-hj₁) + (u : ℤ)*j₁*hshift
  have hdiv : Int.ModEq ((Q*u)*(n₁*v) : ℕ) (b*n₁) (2-2*Q*ell*u*C) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨j₁*k+C*j₂,?_⟩
    push_cast
    linear_combination hj₁ + (Q : ℤ)*u*j₁*hk + (Q : ℤ)*u*C*hlinear
  have hcirc := wPhase_circle_eq_of_modEq
    (Nat.mul_pos (Nat.mul_pos hQ hu) (Nat.mul_pos hn₁ hv)) hdiv
  have hQr : (Q : ℝ) ≠ 0 := by positivity
  have hur : (u : ℝ) ≠ 0 := by positivity
  have hvr : (v : ℝ) ≠ 0 := by positivity
  have hnr : (n₁ : ℝ) ≠ 0 := by positivity
  have hl : ((b*(n₁ : ℤ) : ℤ) : ℝ) / (((Q*u)*(n₁*v) : ℕ) : ℝ) =
      (b : ℝ)/((Q : ℝ)*u*v) := by
    push_cast
    field_simp
  have hr : ((2-2*Q*ell*u*C : ℤ) : ℝ) / (((Q*u)*(n₁*v) : ℕ) : ℝ) =
      (2 : ℝ)/((n₁ : ℝ)*Q*u*v)+
      (-2 : ℝ)*(ell : ℝ)*(C : ℝ)/((n₁ : ℝ)*v) := by
    push_cast
    field_simp
    ring
  rwa [hl,hr,AddCircle.coe_add] at hcirc

/-- Every compatible pair with coprime short multipliers, in particular
distinct primes, has a unique signed shift at the full gcd and the explicit
phase for the actual nonzero Poisson coefficient at every integer frequency. -/
theorem crtNonzeroFrequency_full_gcd {q s₁ s₂ n₁ n₂ : ℕ}
    (hq : 0 < q) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hn₁ : 0 < n₁)
    (hn : n₁.Coprime n₂) (hc : crtCompatible (q*s₁) (q*s₂) n₁ n₂) :
    let t := s₁.gcd s₂
    let Q := q*t
    let u := s₁/t
    let v := s₂/t
    ∃ ell : ℤ, (n₂ : ℤ)-n₁=(Q : ℤ)*ell ∧
      ∀ (M : ℝ) (h : ℤ), crtNonzeroFrequency M (q*s₁) (q*s₂) n₁ n₂ h =
        if h = 0 then 0 else
          (M/((Q : ℝ)*u*v)) • (𝓕 dyadicCutoffSchwartz) ((M/((Q : ℝ)*u*v))*h) *
          fourier h (((2 : ℝ)/((n₁ : ℝ)*Q*u*v) : ℝ) : UnitAddCircle) *
          fourier h (((-2 : ℝ)*(ell : ℝ)*(wPhaseInverse (n₂*u) (n₁*v) : ℝ)/
            ((n₁ : ℝ)*v) : ℝ) : UnitAddCircle) := by
  let t := s₁.gcd s₂
  let u := s₁/t
  let v := s₂/t
  let Q := q*t
  change ∃ ell : ℤ, (n₂ : ℤ)-n₁=(Q : ℤ)*ell ∧ _
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hs₁
  have hd₁ : t ∣ s₁ := Nat.gcd_dvd_left _ _
  have hd₂ : t ∣ s₂ := Nat.gcd_dvd_right _ _
  have htu : t*u=s₁ := Nat.mul_div_cancel' hd₁
  have htv : t*v=s₂ := Nat.mul_div_cancel' hd₂
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hs₁ hd₁) ht
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hs₂ hd₂) ht
  have hQ : 0 < Q := Nat.mul_pos hq ht
  have hQu : Q*u=q*s₁ := by dsimp only [Q]; rw [Nat.mul_assoc, htu]
  have hQv : Q*v=q*s₂ := by dsimp only [Q]; rw [Nat.mul_assoc, htv]
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd ht
  have hunit : (n₂*u).Coprime (n₁*v) := by
    have ha : n₁.Coprime u := hc.1.of_dvd_right (hQu ▸ dvd_mul_left u Q)
    have hb : n₂.Coprime v := hc.2.1.of_dvd_right (hQv ▸ dvd_mul_left v Q)
    exact (hn.symm.mul_right hb).mul_left (ha.symm.mul_right huv)
  have hgcd : (q*s₁).gcd (q*s₂) = Q := Nat.gcd_mul_left _ _ _
  obtain ⟨ell,hell⟩ := (Int.natCast_modEq_iff.mpr hc.2.2).dvd
  rw [hgcd] at hell
  refine ⟨ell,hell,?_⟩
  intro M h
  let b := TwinH2.Linnik.productCRTResidue (q*s₁) (q*s₂) n₁ n₂
  have hb := (TwinH2.Linnik.productCRTResidue_spec hc b).mpr (Int.ModEq.refl _)
  have hlcm : (q*s₁).lcm (q*s₂)=Q*u*v := by
    rw [← hQu,← hQv,Nat.lcm_mul_left,huv.lcm_eq_mul]
    exact (Nat.mul_assoc Q u v).symm
  have hphase := split_reciprocal_phase hQ hu hv hn₁ hunit b ell
    (hQu ▸ hb.1) (hQv ▸ hb.2) hell
  unfold crtNonzeroFrequency
  rw [if_pos hc,hlcm]
  unfold dyadicCutoffPoissonRemainder
  push_cast
  by_cases hh : h=0
  · simp only [if_pos hh]
  · simp only [if_neg hh]
    change _ • _ * fourier h (((b : ℝ)/((Q : ℝ)*u*v) : ℝ) : UnitAddCircle) = _
    rw [hphase]
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,
      Q,u,v,t,Nat.cast_mul,mul_assoc]

#print axioms split_reciprocal_phase
#print axioms crtNonzeroFrequency_full_gcd

end TwinH2.Linnik
