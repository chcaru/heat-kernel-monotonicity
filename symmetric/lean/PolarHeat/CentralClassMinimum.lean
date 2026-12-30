/-
A single finite list computes the distance to the lift throughout the closed coroot cell.
-/
import PolarHeat.CentralFiniteList

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

variable [FiniteDimensional ℝ V] [DiscreteTopology L] {x y : V}

theorem CentralForm.class_minimum (p : CentralForm R L) (w : Weyl R) (hz : z ∈ L) :
    let S := {y | y-z ∈ corootSpan R ∧ InCell (corootSpan R) y}
    S.Finite ∧ ∀ x, InCell (corootSpan R) x →
      IsLeast ((fun y => ‖x-y‖^2/2) '' S) (cost (corootSpan R) z x) := by
  refine ⟨p.rep_finite hz,fun x hx => ?_⟩
  obtain ⟨y,hy,hm⟩ := p.closed_rep w hx hz
  have he : cost (corootSpan R) z x = ‖x-(z+y)‖^2/2 := by
    rw [← cost_translate _ _ _ hy.1,cost,← sub_sub,cell_dist.mp hy.translate]
  refine ⟨⟨z+y,⟨by simpa using hy.1,hm⟩,he.symm⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  have hu := hy.2 _ ha.1
  rw [sub_sub_sub_cancel_right] at hu
  rw [he,← sub_sub]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu 2) two_pos.le
end
end PolarHeat
