import H2SplitBFICellScales
import H2SplitBFIOuterSupport

/-! Price of the integral into the BFI square, for the actual dyadic
prime scales, after fixing the gcd and two signs. The price is summable
with at most one harmonic logarithm. -/

noncomputable section
open Finset Real MeasureTheory Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8

private theorem price_from_square {Z A N Q R t S : ℝ} (hA : 0≤A) (hN : 0<N)
    (hQ : 0<Q) (hR : 0<R) (ht : 1≤t) (hS : 0<S) (hZ : 0≤Z)
    (h : Z^2 ≤ (4*N^2*Q/t^2)*(2*R)^2*(A*(N^2*(Q/t)^3)/S^2)) :
    Z ≤ 4*(A+1)*R*N^2*Q^2/(t^2*S) := by
  have ht0 := zero_lt_one.trans_le ht
  have htp : t^2 ≤ t^3 := pow_le_pow_right₀ ht (by decide : 2≤3)
  have hq' : (Q/t)^3 ≤ Q^3/t^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) htp
  have hA' : A ≤ (A+1)^2 := by nlinarith only [hA,sq_nonneg A]
  have hsq : Z^2 ≤ (4*(A+1)*R*N^2*Q^2/(t^2*S))^2 := by
    apply h.trans
    calc
      _ ≤ (4*N^2*Q/t^2)*(2*R)^2*((A+1)^2*(N^2*(Q^3/t^2))/S^2) := by gcongr
      _ = _ := by ring
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hZ,Real.sqrt_sq (by positivity)] at hs

/-- One estimate for all physical outer subsets, all original bounded
weights and all jointly bounded separated coefficients. The interval holds
for both physical values μ=M and μ=2M. -/
theorem rotated_cell_integral (A₀ : ℤ) (hA₀ : A₀ ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, Dispersion.h2BoxAngles a b c →
      let u := min b c
      let N := Y^u
      let M := Y^(1-u)
      ∀ Q R : ℝ, 1 ≤ Q → Q ≤ 2*Y^(542/1000-u) → 1 ≤ R → R ≤ 2*Y^(u-1/1000) →
      ∀ t : ℕ, 0<t → (t:ℝ)≤Q → ∀ U V : Finset ℕ,
      (∀ j ∈ U, 0 < j ∧ (j:ℝ)≤Q/t) → (∀ r ∈ V, R≤(r:ℝ) ∧ (r:ℝ)≤2*R) →
      ∀ (O : Finset ShiftRow) (forward : Bool),
      (∀ x ∈ O, x.p ∈ boxPrimes N ∧ x.d ∈ boxPrimes N ∧ x.s ∈ U ∧ x.r ∈ V ∧
        0<x.k ∧ shiftAt forward t x) →
      ∀ (W : ℝ → ShiftRow → ℂ) (α : ℝ → ℕ → ℕ → ℂ),
      (∀ ξ x, x ∈ O → ‖W ξ x‖≤2*R) → (∀ ξ h j, ‖α ξ h j‖≤1) →
      ‖(2*(t:ℝ)/Q) • ∫ ξ in Set.Icc 0 (10*M/(R*Q)), ∑ x ∈ O,
          W ξ x*bfiRowValue A₀ ⌊Y^(1/100000:ℝ)*Q^2*R/(M*t)⌋₊ ⌊2*(Q/t)⌋₊
            (α ξ) (x.p*x.s) x.d x.k‖ ≤
        B*Y^(1+u)/((t:ℝ)*Y^(133/100000:ℝ)) := by
  obtain ⟨A,hA,hE⟩ := rotated_cell_energy A₀ hA₀
  refine ⟨80*(A+1),by positivity,?_⟩
  filter_upwards [hE,Dispersion.fg_rotated_prime_modulus_injective,
    eventually_ge_atTop (1:ℝ)] with Y he hi hY
  intro a b c hang
  dsimp only
  intro Q R hQ hQ' hR hR' t ht htQ U V hU hV O forward hO W α hW hα
  let u := min b c
  let N := Y^u
  let M := Y^(1-u)
  let S := Y^(133/100000:ℝ)
  let P := boxPrimes N
  let H := ⌊Y^(1/100000:ℝ)*Q^2*R/(M*t)⌋₊
  let J := ⌊2*(Q/t)⌋₊
  let F := fun ξ : ℝ => ∑ x ∈ O, W ξ x*bfiRowValue A₀ H J (α ξ) (x.p*x.s) x.d x.k
  have hy := zero_lt_one.trans_le hY
  have hN : 0<N := rpow_pos_of_pos hy _
  have hM : 0<M := rpow_pos_of_pos hy _
  have hS : 0<S := rpow_pos_of_pos hy _
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have ht1 : 1≤(t:ℝ) := by exact_mod_cast ht
  have ht0 := zero_lt_one.trans_le ht1
  have hYS : Y^(266/100000:ℝ)=S^2 := by
    dsimp only [S]
    rw [sq,← rpow_add hy]
    congr 1
    ring
  have hMN : M*N^2=Y^(1+u) := by
    dsimp only [M,N]
    rw [sq,← rpow_add hy,← rpow_add hy]
    congr 1
    ring
  have hinj := hi a b c hang U (fun i hi' =>
    ⟨(hU i hi').1,((hU i hi').2.trans (div_le_self hQ0.le ht1)).trans hQ'⟩)
  obtain ⟨hb,hcard⟩ := shift_support N Q R hN hQ0 hR0 t ht U V hU hV O forward hO
  have hpoint (ξ : ℝ) : ‖F ξ‖ ≤ 4*(A+1)*R*N^2*Q^2/((t:ℝ)^2*S) := by
    let E := energy A₀ ⌊4*N*(Q/t)⌋₊ ⌊2*N⌋₊ ⌊N/(R*t)⌋₊ H J (α ξ)
    have hE0 : 0≤E :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hEb := he a b c hang Q R hQ hQ' hR hR' t ht htQ (α ξ) (hα ξ)
    change E ≤ A*(N^2*(Q/t)^3)/Y^(266/100000:ℝ) at hEb
    rw [hYS] at hEb
    have hsum := outer_cauchy_to_energy A₀ ⌊4*N*(Q/t)⌋₊ ⌊2*N⌋₊ ⌊N/(R*t)⌋₊ H J
      O P U t ht forward hinj (fun x hx => by
        obtain ⟨hxp,_,hxs,_,_,hxf⟩ := hO x hx
        exact ⟨hxp,hxs,hxf,hb x hx⟩) (W ξ) (α ξ)
    have hw : (∑ x ∈ O, ‖W ξ x‖^2) ≤ (4*N^2*Q/(t:ℝ)^2)*(2*R)^2 := by
      calc
        _ ≤ ∑ _x ∈ O, (2*R)^2 := sum_le_sum (fun x hx =>
          pow_le_pow_left₀ (norm_nonneg _) (hW ξ x hx) 2)
        _ = (O.card:ℝ)*(2*R)^2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    exact price_from_square hA.le hN hQ0 hR0 ht1 hS (norm_nonneg _)
      (hsum.trans (mul_le_mul hw hEb hE0 (by positivity)))
  let L := 10*M/(R*Q)
  have hL : 0≤L := by dsimp only [L]; positivity
  have hbI := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=F)
    (s:=Set.Icc 0 L) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun ξ _ => hpoint ξ)
  rw [Real.volume_real_Icc_of_le hL,sub_zero] at hbI
  change ‖(2*(t:ℝ)/Q) • ∫ ξ in Set.Icc 0 L, F ξ‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤2*(t:ℝ)/Q by positivity)]
  apply (mul_le_mul_of_nonneg_left hbI (by positivity)).trans_eq
  change _ = 80*(A+1)*Y^(1+u)/((t:ℝ)*S)
  rw [← hMN]
  dsimp only [L]
  field_simp
  <;> ring

end TwinH2.BFISection8

#print axioms TwinH2.BFISection8.rotated_cell_integral
