/-
Equal parity of all tensor degrees is the exact dual-lattice condition on an even flip quotient.
-/
import PolarHeat.EvenMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

def Aligned (J : Fin (n+1) → ℕ) := (∀ i, Even (J i)) ∨ (∀ i, Odd (J i))

theorem aligned_iff : Aligned J ↔ ∀ i j, Even (J i + J j) := by
  simp only [Aligned,Nat.even_iff,Nat.odd_iff]
  constructor
  · rintro (h|h) i j <;> have := h i <;> have := h j <;> omega
  intro h
  by_cases he : J 0 % 2 = 0
  · left; intro i; have := h i 0; omega
  right; intro i; have := h i 0; omega

theorem degrees (hx : integerOn (even f) x) :
    ∃ J, Aligned (n := n) J ∧ ∀ i, 2 * magnitude f x i = J i := by
  have h (i) : ∃ k : ℤ, 2 * ⟪x,f i⟫ = k := by
    obtain ⟨k,hk⟩ := hx _ (sum_mem f i i)
    exact ⟨k,by rw [inner_add_right] at hk; linarith⟩
  choose a ha using h
  refine ⟨fun i => (a i).natAbs,aligned_iff.mpr ?_,?_⟩
  · intro i j
    obtain ⟨k,hk⟩ := hx _ (sum_mem f i j)
    rw [inner_add_right] at hk
    have h' : a i + a j = 2*k := by
      have e : (a i:ℝ) + a j = 2*k := by linarith [ha i,ha j]
      exact_mod_cast e
    rw [Nat.even_iff]
    have := Int.natAbs_eq (a i)
    have := Int.natAbs_eq (a j)
    omega
  intro i
  rw [magnitude,← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul,ha]
  simp only [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

end Spheres
end
end PolarHeat.ClassicalType
