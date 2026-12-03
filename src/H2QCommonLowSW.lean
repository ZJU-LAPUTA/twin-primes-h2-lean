import H2QCommonLowPrimitive
import H2PShortCharacter

/-! The finite low-conductor budget is discharged by the actual short-prime
Siegel--Walfisz theorem. No SW input remains in the final statement. -/

open Finset Real Filter
open scoped BigOperators Classical Topology
set_option maxHeartbeats 2500000

namespace TwinH2.CommonModulusLS

open BombieriVinogradov.LargeSieve
open TwinH2.Linnik TwinH2.PrimeConditions

theorem common_low_scalar_budget {Y C X : ℝ} {S R : ℕ}
    (ht : 1 ≤ Real.log Y) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hSY : (S:ℝ) ≤ Y) (hRY : (R:ℝ) ≤ Y) :
    ((Real.log Y)^100)^2 * (C*X/(Real.log Y)^200)^2 *
      (1+Real.log R)^2 * (1+Real.log S)^3 ≤
        32*C^2*X^2/(Real.log Y)^62 := by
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
    32*C^2*X^2/t^62
  calc
    _ ≤ (t^100)^2*(C*X/t^200)^2*(2*t)^2*(2*t)^3 := by gcongr
    _ = 32*C^2*X^2/t^195 := by field_simp [ht0.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ ht1 (by norm_num : 62 ≤ 195))

/-- Uniform low-conductor prime energy, with C and the threshold before all angles.
This uses the original boxPrimes, not an enlarged or smoothed prime sequence. -/
theorem common_low_prime_outer_log62 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop,
      ∀ (a : ℝ) (S R : ℕ), (9/100:ℝ) ≤ a →
      1 ≤ S → 1 ≤ R → (S:ℝ) ≤ Y → (R:ℝ) ≤ Y →
      (1+Real.log S)^2 *
        (∑ h ∈ Icc 1 S, (1/(h:ℝ)) *
          ∑ q ∈ Icc 1 R, (1/((h*q).totient:ℝ)) *
            ∑ d ∈ (h*q).divisors,
              commonLowEnergy ((Real.log Y)^100)
                (commonFinitePrimeEnergy (TwinH2.boxPrimes (Y^a))) d) ≤
        C*(Y^a)^2/(Real.log Y)^62 := by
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
    _ ≤ _ := common_low_scalar_budget ht hS hR hSY hRY

end TwinH2.CommonModulusLS

#print axioms TwinH2.CommonModulusLS.common_low_prime_outer_log62
