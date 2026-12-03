import H2MaynardW4Phase

/-! Positive integer ranges and the literal joint-coefficient square
in Bombieri--Friedlander--Iwaniec (8.2). -/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.BFISection8

abbrev Short := ℕ × ℕ
abbrev Index := ℕ × (Short × Short)

def carrier (K H J : ℕ) : Finset Index :=
  Icc 1 K ×ˢ ((Icc 1 H ×ˢ Icc 1 J) ×ˢ (Icc 1 H ×ˢ Icc 1 J))

def indexZ (i : Index) : ℕ := i.2.1.2*i.2.2.2

def indexY (a : ℤ) (i : Index) : ℤ :=
  a*(i.1 : ℤ)*((i.2.1.1 : ℤ)*i.2.2.2-(i.2.2.1 : ℤ)*i.2.1.2)

def coefficient (α : ℕ → ℕ → ℂ) (i : Index) : ℂ :=
  α i.2.1.1 i.2.1.2 * conj (α i.2.2.1 i.2.2.2)

def atom (a : ℤ) (c d k : ℕ) (x : Short) : ℂ :=
  TwinH2.MaynardW4.phase c x.2 (a*(k : ℤ)*x.1) d

def energy (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 K,
    ‖∑ x ∈ Icc 1 H ×ˢ Icc 1 J, α x.1 x.2 * atom a c d k x‖^2

def rect (C D z : ℕ) (y : ℤ) : ℂ :=
  ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, TwinH2.MaynardW4.phase c z y d

theorem carrier_spec {K H J : ℕ} {i : Index} (hi : i ∈ carrier K H J) :
    1 ≤ i.1 ∧ i.1 ≤ K ∧ (1 ≤ i.2.1.1 ∧ i.2.1.1 ≤ H) ∧
    (1 ≤ i.2.1.2 ∧ i.2.1.2 ≤ J) ∧ (1 ≤ i.2.2.1 ∧ i.2.2.1 ≤ H) ∧
    (1 ≤ i.2.2.2 ∧ i.2.2.2 ≤ J) := by
  simp only [carrier,mem_product,mem_Icc] at hi
  exact ⟨hi.1.1,hi.1.2,hi.2.1.1,hi.2.1.2,hi.2.2.1,hi.2.2.2⟩

theorem index_bounds {K H J : ℕ} (a : ℤ) {i : Index} (hi : i ∈ carrier K H J) :
    0 < indexZ i ∧ indexZ i ≤ J^2 ∧ (indexY a i).natAbs ≤ a.natAbs*K*(2*H*J) := by
  obtain ⟨hk,hk',hh,hj,hh',hj'⟩ := carrier_spec hi
  constructor
  · exact Nat.mul_pos hj.1 hj'.1
  refine ⟨(Nat.mul_le_mul hj.2 hj'.2).trans_eq (sq J).symm,?_⟩
  simp only [indexY,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
  calc
    _ ≤ i.2.1.1*i.2.2.2+i.2.2.1*i.2.1.2 := by
      simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using
        Int.natAbs_add_le ((i.2.1.1 : ℤ)*i.2.2.2) (-((i.2.2.1 : ℤ)*i.2.1.2))
    _ ≤ H*J+H*J := Nat.add_le_add (Nat.mul_le_mul hh.2 hj'.2) (Nat.mul_le_mul hh'.2 hj.2)
    _ = _ := by ring

#print axioms carrier_spec
#print axioms index_bounds
end TwinH2.BFISection8
