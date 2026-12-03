import H2QCommonPrimeEnergy

/-! The low-conductor SW calculation saves 195 logarithms. The high-conductor
raw bound saves 91 logarithms or has the power gap R ≤ Y^(u-δ). Here 70
logarithms survive both estimates at the original conductor cut log(Y)^100. -/

open Finset Real Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 2500000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open TwinH2.Linnik TwinH2.PrimeConditions

theorem common_high_scalar_budget70 {Y X δ : ℝ} {S R N : ℕ}
    (hY : 1 ≤ Y) (ht : 1 ≤ Real.log Y) (hX : 0 ≤ X)
    (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y)
    (hN : (N:ℝ) ≤ 2*X) (hRX : (R:ℝ) ≤ X/(Y^δ))
    (hgrowth : (Real.log Y)^80 ≤ Y^δ) :
    commonHighOuterBound S R N ((Real.log Y)^100) ≤
      commonHighConstant*X^2/(Real.log Y)^70 := by
  let t := Real.log Y
  let κ : ℝ := 1/Real.log 2+1
  let ell : ℝ := 18+6/Real.log 2
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hY0 : 0 < Y := by linarith
  have hyδ : 0 < Y^δ := Real.rpow_pos_of_pos hY0 _
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < κ := by dsimp [κ]; positivity
  have hl : 0 < ell := by dsimp [ell]; positivity
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hls : Real.log S ≤ t := Real.log_le_log hS0 hSY
  have hlr : Real.log R ≤ t := Real.log_le_log hR0 hRY
  have hls0 : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
  have hlr0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hlsb : 1+Real.log S ≤ 2*t := by linarith
  have hlrb : 1+Real.log R ≤ 2*t := by linarith
  have hK : ((Nat.log2 R+1:ℕ):ℝ) ≤ κ*t := by
    have hn : (Nat.log2 R:ℝ) ≤ Real.log R/Real.log 2 := Real.log2_le_logb R
    have hd := div_le_div_of_nonneg_right hlr h2.le
    calc
      _ = (Nat.log2 R:ℝ)+1 := by simp only [Nat.cast_add,Nat.cast_one]
      _ ≤ t/Real.log 2+1 := by linarith
      _ ≤ t/Real.log 2+t := by linarith
      _ = _ := by dsimp [κ]; ring
  have hlog : commonLogCost S R ≤ ell*t := commonLogCost_le_log hS hR hSY hRY ht
  have hpref :
      (1+Real.log S)^2*((1+Real.log R)^2*((Nat.log2 R+1:ℕ):ℝ)*
        (1+Real.log S)^4) ≤ 256*κ*t^9 := by
    calc
      _ ≤ (2*t)^2*((2*t)^2*(κ*t)*(2*t)^4) := by gcongr
      _ = _ := by ring
  have hNsq : (N:ℝ)^2 ≤ 4*X^2 := by
    calc
      _ ≤ (2*X)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN _
      _ = _ := by ring
  have hNR : (N:ℝ)*(R:ℝ) ≤ 2*X^2/(Y^δ) := by
    calc
      _ ≤ (2*X)*(X/(Y^δ)) :=
        mul_le_mul hN hRX (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcost : commonHighCost S R N (t^100) ≤
      8*X^2/t^100 + 8*ell*X^2*t/(Y^δ) := by
    unfold commonHighCost
    calc
      _ ≤ 2*(4*X^2)/t^100 + 4*(2*X^2/(Y^δ))*(ell*t) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNsq (by norm_num)) (by positivity)
        · have hm := mul_le_mul
            (mul_le_mul_of_nonneg_left hNR (by norm_num : (0:ℝ)≤4))
            hlog (commonLogCost_nonneg hS hR) (by positivity)
          simpa only [mul_assoc] using hm
      _ = _ := by ring
  have hfirst : X^2/t^91 ≤ X^2/t^70 :=
    div_le_div_of_nonneg_left (sq_nonneg X) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 70 ≤ 91))
  have hsecond0 : t^10/(Y^δ) ≤ 1/t^70 := by
    apply (div_le_div_iff₀ hyδ (pow_pos ht0 _)).2
    change t^10*t^70 ≤ 1*(Y^δ)
    have hg : t^80 ≤ Y^δ := hgrowth
    convert hg using 1 <;> ring
  have hsecond : ell*X^2*t^10/(Y^δ) ≤ ell*X^2/t^70 := by
    calc
      _ = (ell*X^2)*(t^10/(Y^δ)) := by ring
      _ ≤ (ell*X^2)*(1/t^70) := mul_le_mul_of_nonneg_left hsecond0 (by positivity)
      _ = _ := by ring
  change commonHighOuterBound S R N (t^100) ≤ commonHighConstant*X^2/t^70
  calc
    _ = ((1+Real.log S)^2*((1+Real.log R)^2*((Nat.log2 R+1:ℕ):ℝ)*
          (1+Real.log S)^4))*commonHighCost S R N (t^100) := by
      unfold commonHighOuterBound
      ring
    _ ≤ (256*κ*t^9)*(8*X^2/t^100+8*ell*X^2*t/(Y^δ)) :=
      mul_le_mul hpref hcost (commonHighCost_nonneg hS hR (pow_pos ht0 _)) (by positivity)
    _ = 2048*κ*(X^2/t^91+ell*X^2*t^10/(Y^δ)) := by
      field_simp [ht0.ne',hyδ.ne']; ring
    _ ≤ 2048*κ*(X^2/t^70+ell*X^2/t^70) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
    _ = _ := by dsimp [commonHighConstant,κ,ell]; ring

/-- Threshold precedes X,S,R,N; delta is the only fixed positive power gap. -/
theorem common_high_outer_eventually70 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X : ℝ) (S R N : ℕ),
      0 ≤ X → 1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (N:ℝ) ≤ 2*X → (R:ℝ) ≤ X/(Y^δ) →
      commonHighOuterBound S R N ((Real.log Y)^100) ≤
        commonHighConstant*X^2/(Real.log Y)^70 := by
  have hg := (isLittleO_log_rpow_rpow_atTop ((80:ℕ):ℝ) hδ).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [hg,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (Real.exp 1)]
    with Y hgrowth hY hYe
  have hY0 : 0 < Y := by linarith
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  have hp : (Real.log Y)^80 ≤ Y^δ := by
    have hpa : |(Real.log Y)^80| ≤ Y^δ := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,
        abs_of_nonneg (Real.rpow_nonneg hY0.le δ)] using hgrowth
    exact (le_abs_self _).trans hpa
  intro X S R N hX hS hR hSY hRY hN hRX
  exact common_high_scalar_budget70 hY ht hX hS hR hSY hRY hN hRX hp

/-- The actual high-conductor energy, including the original two harmonic factors,
has a uniform log^(-70) bound with no remaining analytic assumption. -/
theorem common_high_primitive_outer_log70 (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (X : ℝ) (S R N : ℕ) (a : ℤ → ℂ) (M : ℤ),
      0 ≤ X → 1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (N:ℝ) ≤ 2*X → (R:ℝ) ≤ X/(Y^δ) →
      (∀ n ∈ Ioc M (M+N), ‖a n‖ ≤ 1) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonHighPrimitiveEnergy ((Real.log Y)^100) a M N d) ≤
        commonHighConstant*X^2/(Real.log Y)^70 := by
  filter_upwards [common_high_outer_eventually70 δ hδ,eventually_ge_atTop (Real.exp 1)]
    with Y hbound hYe
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  intro X S R N a M hX hS hR hSY hRY hN hRX ha
  calc
    _ ≤ commonHighOuterBound S R N ((Real.log Y)^100) :=
      mul_le_mul_of_nonneg_left
        (common_high_primitive_outer S R hS hR ((Real.log Y)^100)
          (pow_pos (by linarith) _) a M N ha) (sq_nonneg _)
    _ ≤ _ := hbound X S R N hX hS hR hSY hRY hN hRX

theorem common_low_scalar_budget70 {Y C X : ℝ} {S R : ℕ}
    (ht : 1 ≤ Real.log Y) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y) :
    ((Real.log Y)^100)^2 * (C*X/(Real.log Y)^200)^2 *
      (1+Real.log R)^2 * (1+Real.log S)^3 ≤
        32*C^2*X^2/(Real.log Y)^70 := by
  let t := Real.log Y
  have ht1 : 1 ≤ t := ht
  have ht0 : 0 < t := by linarith
  have hS0 : 0 < (S:ℝ) := by exact_mod_cast hS
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hls : Real.log S ≤ t := Real.log_le_log hS0 hSY
  have hlr : Real.log R ≤ t := Real.log_le_log hR0 hRY
  have hls0 : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS)
  have hlr0 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have hlsb : 1+Real.log S ≤ 2*t := by linarith
  have hlrb : 1+Real.log R ≤ 2*t := by linarith
  change (t^100)^2*(C*X/t^200)^2*(1+Real.log R)^2*(1+Real.log S)^3 ≤
    32*C^2*X^2/t^70
  calc
    _ ≤ (t^100)^2*(C*X/t^200)^2*(2*t)^2*(2*t)^3 := by gcongr
    _ = 32*C^2*X^2/t^195 := by field_simp [ht0.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 70 ≤ 195))

/-- Uniform low-conductor prime energy, with C and the threshold before all angles.
This uses the original boxPrimes, not an enlarged or smoothed prime sequence. -/
theorem common_low_prime_outer_log70 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonLowEnergy ((Real.log Y)^100)
                (commonFinitePrimeEnergy (TwinH2.boxPrimes (Y^a))) d) ≤
        C*(Y^a)^2/(Real.log Y)^70 := by
  obtain ⟨C,hC,hSW⟩ :=
    boxPrime_character_siegelWalfisz_short_scale
      (A:=((200:ℕ):ℝ)) (B:=((100:ℕ):ℝ)) (by norm_num) (by norm_num)
  refine ⟨32*C^2,by positivity,?_⟩
  filter_upwards [hSW,eventually_ge_atTop (Real.exp 1)] with Y hSW hYe
  have ht : 1 ≤ Real.log Y := by
    calc
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hYe
  intro a S R ha hS hR hSY hRY
  let P := TwinH2.boxPrimes (Y^a)
  have hp (d : ℕ) (hd : 0 < d) (hdH : (d:ℝ) ≤ (Real.log Y)^100) :
      commonFinitePrimeEnergy P d ≤
        (d:ℝ)*(C*Y^a/(Real.log Y)^200)^2 := by
    apply common_finite_prime_energy_le P hd
    intro χ hχ
    have hh := hSW a ha d 1 hd (by norm_num)
      (by simpa only [Real.rpow_natCast] using hdH) χ (mem_erase.mp hχ).1
    simpa [P,finitePrimeCharacterSum,Real.rpow_natCast] using hh
  calc
    _ ≤ ((Real.log Y)^100)^2*(C*Y^a/(Real.log Y)^200)^2 *
        (1+Real.log R)^2*(1+Real.log S)^3 :=
      common_low_conductor_outer S R hS hR (by positivity) (sq_nonneg _)
        (commonFinitePrimeEnergy P) (commonFinitePrimeEnergy_nonneg P) hp
    _ ≤ _ := common_low_scalar_budget70 ht hS hR hSY hRY

theorem common_boxPrime_character_energy_log70 (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (R:ℝ) ≤ Y^(a-δ) →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R,
            primitiveDivisorCharacterEnergy (TwinH2.boxPrimes (Y^a)) (h*q)) ≤
        C*Y^(2*a)/(Real.log Y)^70 := by
  obtain ⟨Cl,hCl,hLow⟩ := common_low_prime_outer_log70
  refine ⟨Cl+commonHighConstant,add_pos hCl commonHighConstant_pos,?_⟩
  filter_upwards [hLow,common_high_primitive_outer_log70 δ hδ,eventually_ge_atTop (2:ℝ)]
    with Y hLow hHigh hY
  intro a S R ha hS hR hSY hRY hRcut
  have hY0 : 0 < Y := by linarith
  let X := Y^a
  let P := TwinH2.boxPrimes X
  let N : ℕ := ⌊2*X⌋₊
  let H := (Real.log Y)^100
  have hX : 0 < X := Real.rpow_pos_of_pos hY0 _
  have hP : P ⊆ Icc 1 N := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hN : (N:ℝ) ≤ 2*X := Nat.floor_le (by positivity)
  have hRX : (R:ℝ) ≤ X/(Y^δ) := by
    simpa only [Real.rpow_sub hY0] using hRcut
  have hlo :
      commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) ≤
        Cl*X^2/(Real.log Y)^70 :=
    hLow a S R ha hS hR hSY hRY
  have hhi :
      commonOuterEnergy S R
        (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) ≤
        commonHighConstant*X^2/(Real.log Y)^70 :=
    hHigh X S R N (commonFiniteCoefficient P) 0 hX.le hS hR hSY hRY hN hRX
      (fun n hn => commonFiniteCoefficient_norm P n)
  have htotal : commonOuterEnergy S R (commonFinitePrimeEnergy P) ≤
      (Cl+commonHighConstant)*X^2/(Real.log Y)^70 := by
    calc
      _ ≤ commonOuterEnergy S R (fun d =>
          commonLowEnergy H (commonFinitePrimeEnergy P) d +
            commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N d) :=
        commonOuterEnergy_mono S R (fun d => common_finite_energy_low_high P N hP H d)
      _ = commonOuterEnergy S R (commonLowEnergy H (commonFinitePrimeEnergy P)) +
          commonOuterEnergy S R (commonHighPrimitiveEnergy H (commonFiniteCoefficient P) 0 N) :=
        commonOuterEnergy_add S R _ _
      _ ≤ Cl*X^2/(Real.log Y)^70+commonHighConstant*X^2/(Real.log Y)^70 :=
        add_le_add hlo hhi
      _ = _ := by ring
  have hpow : X^2 = Y^(2*a) := by
    dsimp [X]
    rw [pow_two,← Real.rpow_add hY0]
    congr 1
    ring
  rw [commonOuterEnergy_eq_primitiveDivisor P S R,hpow] at htotal
  exact htotal


#print axioms common_high_primitive_outer_log70
#print axioms common_low_prime_outer_log70
#print axioms common_boxPrime_character_energy_log70
end TwinH2.CommonModulusLS
