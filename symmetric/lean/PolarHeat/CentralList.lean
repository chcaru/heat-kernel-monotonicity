/-
Explicit simultaneous finite distance lists with no genericity condition on the point.
-/
import PolarHeat.CentralNearest

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {z ξ : V}

variable {x y w : V}
open PDE Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}

def centralList (Q : Submodule ℤ V) (z : V) := {w | w-z ∈ Q ∧ InCell Q w}

theorem centralList.finite [FiniteDimensional ℝ V] (Q : Submodule ℤ V)
    [DiscreteTopology Q] (z : V) : (centralList Q z).Finite := by
  refine ((finite_period_ball Q (-z) ‖z‖).image (fun y => z+y)).subset ?_
  rintro w ⟨hw,hc⟩
  refine ⟨w-z,⟨?_,hw⟩,add_sub_cancel _ _⟩
  rw [Metric.mem_closedBall,dist_eq_norm_sub,sub_neg_eq_add,sub_add_cancel]
  simpa using hc.2 (w-z) hw

variable [FiniteDimensional ℝ V] [DiscreteTopology ↥(corootSpan R)]

theorem centralList.minimum (p : CentralForm R L) (hw : Weyl R)
    (hz : z ∈ L) (hx : InCell (corootSpan R) x) :
    IsLeast ((fun w => ‖x-w‖^2 / 2) '' centralList (corootSpan R) z)
      (cost (corootSpan R) z x) := by
  obtain ⟨y,hy,hc⟩ := central_nearest p hw hz hx
  rw [← cost_translate _ _ _ hy.1,cost,← sub_sub,cell_dist.mp hy.translate]
  refine ⟨⟨z+y,⟨by simpa using hy.1,hc⟩,by dsimp; rw [← sub_sub]⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  have he := hy.2 (w-z) hw.1
  rw [show x-z-(w-z) = x-w by abel] at he
  dsimp
  gcongr
end
end PolarHeat
