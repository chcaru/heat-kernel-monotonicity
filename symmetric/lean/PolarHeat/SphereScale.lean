/-
The energy before multiplication by the Fourier rate and positivity outside the constant sector.
-/
import PolarHeat.SphereLevels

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

def unscaled (r s : ℝ) (J : Fin (n+1) → ℕ) := total s J / (4*r)

theorem scale (r s : ℝ) (J : Fin (n+1) → ℕ) :
    rate (unscaled r s J) = level r s J := by
  rw [rate,unscaled,level]
  ring

theorem total_pos (hs : 0 < s) (hJ : J ≠ 0) : 0 < total s J := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hJ
  have h' : 0 < J i := Nat.pos_of_ne_zero hi
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩ <;> unfold eigen <;> positivity

theorem unscaled_pos (hr : 0 < r) (hs : 0 < s) (hJ : J ≠ 0) :
    0 < unscaled r s J := div_pos (total_pos hs hJ) (by positivity)

end Spheres
end
end PolarHeat.ClassicalType
