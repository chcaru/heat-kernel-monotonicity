/-
The lifted one-parameter subgroups and their matrix derivatives.
-/
import SpinCover.SpinExponent

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def move (X : Tangent n) (s : ℝ) : GroupEl n :=
  ⟨(ray X.property s,ray (velocity_mem X) s),by
    constructor
    · intro i
      change rep (ray (velocity_mem X) s) * R i = R i * rep (ray (velocity_mem X) s)
      rw [rep_ray]
      exact ((show Commute (velocity X) (R i) from velocity_comm X i).smul_left s).exp_left
    intro x
    change rep (ray (velocity_mem X) s) * gamma x = gamma (rep (ray X.property s) x) *
      rep (ray (velocity_mem X) s)
    rw [rep_ray,rep_ray,vector_exp]⟩

@[simp] theorem cover_move (X : Tangent n) (s : ℝ) :
    cover (move X s) = ray X.property s := rfl

@[simp] theorem blade_move (X : Tangent n) (s : ℝ) :
    blade (move X s) = ray (velocity_mem X) s := rfl

@[simp] theorem move_zero (X : Tangent n) : move X 0 = 1 := by
  apply ext <;> simp

theorem move_add (X : Tangent n) (s t : ℝ) : move X (s+t) = move X s * move X t :=
  blade_inj (by rw [map_mul,blade_move,blade_move,blade_move,ray_add])

@[fun_prop] theorem move_cont (X : Tangent n) : Continuous (move X) :=
  blade_topology.isInducing.continuous_iff.mpr (ray_continuous (velocity_mem X))

def liftVel : Tangent n →ₗ[ℝ] PairOp n := (realForm n).lie.subtype.prod velocity

theorem move_deriv (g : GroupEl n) (X : Tangent n) (s : ℝ) :
    HasDerivAt (fun t => embed (g * move X t))
      (embed (g * move X s) * liftVel X) s :=
  (ray_deriv X.property (cover g) s).prodMk (ray_deriv (velocity_mem X) (blade g) s)
end
end HeatKernel.Spin
