import H2MaynardW4LongRow
import H2MaynardW4Count

/-! The square before (8.4) expands into the same integral phases and
bounded complex coefficients as the finite (z,y) fibers. -/
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4

theorem phase_norm_le (c z : ℕ) (y b : ℤ) : ‖phase c z y b‖ ≤ 1 := by
  by_cases hc : c=0
  · simp [phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z
  · by_cases hb : IsUnit (b : ZMod c)
    · simp only [phase,dif_neg hc,if_pos hz,reciprocalPhase,if_pos hb,stdAddChar_norm,le_refl]
    · simp only [phase,dif_neg hc,if_pos hz,reciprocalPhase,if_neg hb,norm_zero,zero_le_one]
  · simp only [phase,dif_neg hc,if_neg hz,norm_zero,zero_le_one]

theorem phase_eq_inverse (c z : ℕ) [NeZero c] (y b : ℤ)
    (hz : c.Coprime z) (hb : IsUnit (b : ZMod c)) :
    phase c z y b = ZMod.stdAddChar ((y : ZMod c)*((b : ZMod c)*z)⁻¹) := by
  have hi : ((b : ZMod c)*z)⁻¹=(c.gcdB z : ZMod c)*(b : ZMod c)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = ((z : ZMod c)*(c.gcdB z : ZMod c))*((b : ZMod c)*(b : ZMod c)⁻¹) := by ring
      _ = _ := by rw [bezout_residue_inverse c z hz,ZMod.mul_inv_of_unit _ hb,one_mul]
  simp only [phase,dif_neg (NeZero.ne c),if_pos hz,reciprocalPhase,if_pos hb,hi,Int.cast_mul,mul_assoc]

private theorem char_mul_conj {c : ℕ} [NeZero c] (x y : ZMod c) :
    ZMod.stdAddChar x*conj (ZMod.stdAddChar y)=ZMod.stdAddChar (x-y) := by
  have h : ZMod.stdAddChar y*conj (ZMod.stdAddChar y)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,stdAddChar_norm]
    norm_num
  calc
    _ = (ZMod.stdAddChar (x-y)*ZMod.stdAddChar y)*conj (ZMod.stdAddChar y) := by
      rw [← AddChar.map_add_eq_mul,sub_add_cancel]
    _ = _ := by rw [mul_assoc,h,mul_one]

theorem phase_mul_conj (c s t : ℕ) (b d h k : ℤ) :
    phase c s (d*h) b*conj (phase c t (d*k) b) =
      phase c (s*t) (d*(h*t-k*s)) b := by
  by_cases hc : c=0
  · simp [phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hs : c.Coprime s
  · by_cases ht : c.Coprime t
    · have hst := hs.mul_right ht
      by_cases hb : IsUnit (b : ZMod c)
      · have hprod := bezout_residue_inverse c (s*t) hst
        push_cast at hprod
        have factor (x v r w : ZMod c) (hx : x*v=1) (hr : x*r*w=1) : v=r*w := by
          calc
            v = v*((x*r)*w) := by rw [hr,mul_one]
            _ = (x*v)*(r*w) := by ring
            _ = _ := by rw [hx,one_mul]
        have hsi := factor _ _ _ _ (bezout_residue_inverse c s hs) hprod
        have hti := factor _ _ _ _ (bezout_residue_inverse c t ht) (by simpa only [mul_comm (s : ZMod c) t] using hprod)
        simp only [phase,dif_neg hc,if_pos hs,if_pos ht,if_pos hst,reciprocalPhase,if_pos hb,
          char_mul_conj,Int.cast_mul,Int.cast_sub,Int.cast_natCast,hsi,hti]
        congr 1
        ring
      · simp [phase,reciprocalPhase,hc,hb]
    · have hx : ¬ c.Coprime (s*t) := fun hh => ht (Nat.coprime_mul_iff_right.mp hh).2
      simp [phase,hc,ht,hx]
  · have hx : ¬ c.Coprime (s*t) := fun hh => hs (Nat.coprime_mul_iff_right.mp hh).1
    simp [phase,hc,hs,hx]

def square (a f b : ℤ) (c : ℕ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) : ℂ :=
  ((‖∑ s ∈ S, ∑ h ∈ H, w s*phase c s (a*f*h) b‖^2 : ℝ) : ℂ)

theorem square_expand (a f b : ℤ) (c : ℕ) (S : Finset ℕ) (H : Finset ℤ) (w : ℕ → ℂ) :
    square a f b c S H w =
      ∑ u ∈ S ×ˢ H, ∑ v ∈ S ×ˢ H,
        coefficient w (f,u,v)*phase c (signedIndex a (f,u,v)).1 (signedIndex a (f,u,v)).2 b := by
  have hnorm (q : ℂ) : ((‖q‖^2 : ℝ) : ℂ)=q*conj q := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  let T := S ×ˢ H
  let g : Short → ℂ := fun u => w u.1*phase c u.1 (a*f*u.2) b
  have he : square a f b c S H w = (∑ u ∈ T, g u)*conj (∑ u ∈ T, g u) := by
    simp only [square,hnorm,T,g,sum_product]
  rw [he,map_sum,sum_mul]
  simp only [mul_sum,T,g,sum_product,map_mul]
  apply sum_congr rfl
  intro s hs
  calc
    _ = ∑ t ∈ S, ∑ h ∈ H, ∑ k ∈ H,
      (w s*phase c s (a*f*h) b)*(conj (w t)*conj (phase c t (a*f*k) b)) := sum_comm
    _ = ∑ t ∈ S, ∑ k ∈ H, ∑ h ∈ H,
      coefficient w (f,(s,k),(t,h))*
        phase c (signedIndex a (f,(s,k),(t,h))).1 (signedIndex a (f,(s,k),(t,h))).2 b := by
      apply sum_congr rfl
      intro t ht
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro h hh
      change _ = (w s*conj (w t))*phase c (s*t) (a*f*(h*t-k*s)) b
      rw [← phase_mul_conj]
      ring
    _ = _ := sum_comm

#print axioms phase_norm_le
#print axioms phase_eq_inverse
#print axioms phase_mul_conj
#print axioms square_expand
end TwinH2.MaynardW4
