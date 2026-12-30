/-
Select a least-norm representative among ties for the distance from a central lift.
-/
import PolarHeat.SheetDistance

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {z ξ : V}

variable {x y w : V}

theorem minimum_nearest [FiniteDimensional ℝ V] (Q : Submodule ℤ V)
    [DiscreteTopology Q] (x z : V) :
    ∃ y, Nearest Q (x-z) y ∧ ∀ w, Nearest Q (x-z) w → ‖z+y‖^2 ≤ ‖z+w‖^2 := by
  classical
  let A := {y | Nearest Q (x-z) y}
  have hf : A.Finite := by
    refine (finite_period_ball Q (x-z) ‖(x-z)-0‖).subset ?_
    intro y hy
    exact ⟨by rw [Metric.mem_closedBall,dist_eq_norm_sub']; exact hy.2 _ Q.zero_mem,hy.1⟩
  obtain ⟨u,hu⟩ := exists_nearest Q (x-z)
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image hf.toFinset (fun j => ‖z+j‖^2)
    ⟨u,hf.mem_toFinset.mpr hu⟩
  exact ⟨y,hf.mem_toFinset.mp hy,fun w hw => hm _ (hf.mem_toFinset.mpr hw)⟩
end
end PolarHeat
