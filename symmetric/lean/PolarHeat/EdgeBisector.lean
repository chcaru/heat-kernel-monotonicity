/-
Two and only two nearest periods at the midpoint of a nonsplit flip.
-/
import PolarHeat.EdgeMidpoint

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

theorem Edge.midpoint (h : Edge R L i j) (p : Periods R L Q)
    (hn : axis R i ∉ L) (z : V) :
    Nearest L (mid (axis R i + axis R j)) z ↔ z = 0 ∨ z = axis R i + axis R j := by
  have hm := pair_mid p h.left h.ne.symm
  have hj := mt (h.path.component p h.left).2.2.1.mpr hn
  constructor
  · intro hz
    obtain ⟨e,a,b⟩ := pair_tie p h.left h.ne.symm hz
    rcases a with ha|ha <;> rcases b with hb|hb <;> rw [ha,hb] at e
    · exact Or.inl (by simpa using e)
    · exact (hj (by simpa [e] using hz.1)).elim
    · exact (hn (by simpa [e] using hz.1)).elim
    exact Or.inr e
  rintro (rfl|rfl)
  · exact hm
  rw [hm.nearest_iff h.flip,mid,real_inner_smul_left,real_inner_self_eq_norm_sq]
  ring

theorem Edge.labels (h : Edge R L i j) (p : Periods R L Q) :
    CentralValues R (axis R i + axis R j) := by
  intro k
  rw [inner_add_right]
  by_cases ha : k = i
  · subst k; simp [p.eval,axis_orth h.right h.ne]
  by_cases hb : k = j
  · subst k; simp [p.eval,axis_orth h.left h.ne.symm]
  simp [axis_orth h.left ha,axis_orth h.right hb]

end Flips
end
end PolarHeat.Deck
