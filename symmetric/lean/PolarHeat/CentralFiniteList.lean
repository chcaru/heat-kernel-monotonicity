/-
Each central class has a finite list of minimal representatives.
-/
import PolarHeat.CentralClosedRepresentative
import PolarHeat.SheetDistance

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

variable [FiniteDimensional ℝ V] [DiscreteTopology L] {x y : V}

omit [Fintype ι] in
lemma CentralForm.rep_finite (p : CentralForm R L) (hz : z ∈ L) :
    {y | y-z ∈ corootSpan R ∧ InCell (corootSpan R) y}.Finite := by
  refine (finite_period_ball L 0 ‖z‖).subset ?_
  rintro y ⟨hy,hc⟩
  refine ⟨?_,(L.sub_mem_iff_left hz).mp (p.lower hy)⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  simpa using hc.2 _ hy
end
end PolarHeat
