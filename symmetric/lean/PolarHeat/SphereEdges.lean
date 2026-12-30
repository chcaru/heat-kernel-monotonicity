/-
The graph of equal-radius pair flips is a disjoint union of complete graphs.
-/
import PolarHeat.EqualRadiusPairs
import PolarHeat.PairCoordinates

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

structure Edge (R : ι → Factor V) (L : Submodule ℤ V) (i j : ι) : Prop
    extends EqualRadius R i j where
  flip : axis R i + axis R j ∈ L

def Together (R : ι → Factor V) (L : Submodule ℤ V) (i j : ι) :=
  Relation.EqvGen (Edge R L) i j

theorem Edge.symm (h : Edge R L i j) : Edge R L j i :=
  ⟨⟨h.ne.symm,h.right,h.left,h.length.symm⟩,by rw [add_comm];exact h.flip⟩

theorem twice (p : Periods R L Q) (j : ι) : (2:ℤ) • axis R j ∈ L := by
  rw [← Int.cast_smul_eq_zsmul ℝ]
  norm_num
  exact p.sub (p.coroot j)

theorem Edge.close (p : Periods R L Q) (h : Edge R L i j) (h' : Edge R L j k)
    (hne : i ≠ k) : Edge R L i k := by
  refine ⟨⟨hne,h.left,h'.right,h.length.trans h'.length⟩,?_⟩
  have hm := L.sub_mem (L.add_mem h.flip h'.flip) (twice p j)
  rw [two_zsmul,show axis R i + axis R j + (axis R j + axis R k) -
    (axis R j + axis R j) = axis R i + axis R k by abel] at hm
  exact hm

theorem Together.adjacent (p : Periods R L Q) (h : Together R L i j) :
    i = j ∨ Edge R L i j := by
  induction h with
  | rel _ _ e => exact Or.inr e
  | refl => exact Or.inl rfl
  | symm _ _ _ ih => exact ih.imp Eq.symm Edge.symm
  | trans a b c _ _ ih ij =>
    rcases ih with rfl|e
    · exact ij
    rcases ij with rfl|e'
    · exact Or.inr e
    exact or_iff_not_imp_left.mpr (e.close p e')

end Flips
end
end PolarHeat.Deck
