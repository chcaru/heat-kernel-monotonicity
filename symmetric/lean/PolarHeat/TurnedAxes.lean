/-
The sum and difference frame sends the parity lattice to an orthogonal cube.
-/
import PolarHeat.RankTwo
import PolarHeat.EvenDispersion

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

variable {a : Fin 2 → V}

def turn (a : Fin 2 → V) : Fin 2 → V := ![a 0 + a 1,a 0 - a 1]

omit [InnerProductSpace ℝ V] in
theorem parity (a : Fin 2 → V) : even a = cube (turn a) := by
  rw [even_two,turn,cube_two]

theorem rotated (h : Chart r a) : Chart (2*r) (turn a) := by
  have hv := h.size 0
  have hw := h.size 1
  have ho := h.hf.ortho 0 1 (by decide)
  have hr := h.positive
  refine ⟨square_two (by positivity) ?_ ?_ ?_,span_turn (span_pair h.spans)⟩
  · rw [norm_add_sq_real,hv,hw,ho];ring
  · rw [norm_sub_sq_real,hv,hw,ho];ring
  · rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm (a 0) (a 1),ho,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv,hw];ring

def point (a : Fin 2 → V) (u v : ℝ) := u • turn a 0 + v • turn a 1

theorem entries (h : Chart r a) (u v : ℝ) :
    entry r a (point a u v) 0 = u + v ∧ entry r a (point a u v) 1 = u - v := by
  simp [point,turn,entry,inner_add_right,inner_sub_right,real_inner_smul_right,h.dual]
  ring

end Spheres
end
end PolarHeat.ClassicalType
