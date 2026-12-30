/-
Every single-factor period stays in just one block or has zero projection onto the component.
-/
import PolarHeat.ComponentProjection

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

variable [Fintype ι]

lemma project_single (p : Periods R L Q) (hi : isolated R i) (hz : single R z) :
    project R L i z = z ∨ project R L i z = 0 := by
  classical
  by_cases h : ∃ j ∈ component R L i, touched R z j
  · obtain ⟨j,hj,h⟩ := h
    have hb := ((component_iff.mp hj).component p hi).1
    have he := p.restore hb hz h
    left
    rw [project,sum_eq_single_of_mem j hj,he]
    intro k _ hk
    conv_lhs => arg 2; rw [← he]
    simp [part,real_inner_smul_right,axis_orth hb hk]
  right
  exact sum_eq_zero fun j hj => part_zero (fun h' => h ⟨j,hj,h'⟩)

omit [Fintype ι] in
lemma signed_same (p : Periods R L Q) (hx : x = axis R j ∨ x = -axis R j) :
    axis R j - x ∈ L := by
  rcases hx with rfl|rfl
  · simp
  rw [sub_neg_eq_add,← two_zsmul]
  exact twice p j

end Flips
end
end PolarHeat.Deck
