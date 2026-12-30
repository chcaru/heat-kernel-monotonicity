/-
Equal radii throughout a component, propagation of singles and availability of the axis differences.
-/
import PolarHeat.SphereEdges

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

theorem Together.self (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) :
    Together R L i i := Relation.EqvGen.refl _

theorem Together.symm (h : Together R L i j) : Together R L j i :=
  Relation.EqvGen.symm _ _ h

theorem Together.trans (h : Together R L i j) (h' : Together R L j k) :
    Together R L i k := Relation.EqvGen.trans _ _ _ h h'

theorem Edge.path (h : Edge R L i j) : Together R L i j :=
  Relation.EqvGen.rel i j h

theorem Together.component (h : Together R L i j) (p : Periods R L Q)
    (hi : isolated R i) :
    isolated R j ∧ ‖axis R i‖^2 = ‖axis R j‖^2 ∧
    (axis R i ∈ L ↔ axis R j ∈ L) ∧ axis R i - axis R j ∈ L := by
  rcases h.adjacent p with rfl|a
  · simp [hi]
  refine ⟨a.right,by rw [p.length,p.length,a.length],
    ⟨fun h' => by simpa [add_comm] using L.sub_mem a.flip h',
     fun h' => by simpa using L.sub_mem a.flip h'⟩,?_⟩
  have hm := L.sub_mem a.flip (twice p j)
  rw [two_zsmul,show axis R i + axis R j - (axis R j+axis R j) = axis R i-axis R j by abel] at hm
  exact hm

end Flips
end
end PolarHeat.Deck
