/-
Complete first projection in equal dimension at all scales, including the resonance.
-/
import PolarHeat.SphereFirstSet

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

variable {B : Fin (n+1) → ℕ} {T : (V → ℝ) →ₗ[ℝ] ℝ}

variable {τ : Type} {D : Spectrum V τ} {F G : V → ℝ}

theorem Formula.first_layer (h : Formula r s f D) (hr : 0 < r) (hs : 1 ≤ s) (hn : 2 ≤ n) :
    D.layer (rate (minimum n r 0 s)) =
      quadraticTerm r s f + if n = 2 ∧ s = 1 then linearTerm r s f else 0 := by
  have hp : 0 < s := by linarith
  obtain ⟨U,hU,he⟩ := h (minimum n r 0 s)
  have ht (J) : J ∈ U ↔ J ∈ pairSet n ∨ (n = 2 ∧ s = 1) ∧ J = 1 := by
    rw [hU,level,minimum_level hr hs hn,mul_right_inj' (by positivity : π^2/r ≠ 0),
      first_set hs hn]
  rw [he]
  split
  · rename_i a
    rw [show U = insert 1 (pairSet n) by ext J; rw [ht,Finset.mem_insert];tauto]
    exact both_terms hp r f
  rename_i a
  rw [show U = pairSet n by ext J; simp [ht,a],add_zero]
  exact quadratic_term hp r f

end Spheres
end
end PolarHeat.ClassicalType
