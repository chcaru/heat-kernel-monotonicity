/-
On a curved block only the roots in that component enter its positive scalar moment.
-/
import PolarHeat.ActiveCurvature

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Curved

variable (p : Periods R L Q) (w : Weyl R)
include p w

open Classical in
lemma component (hx : x ∈ block R i) :
    ∑ j ∈ univ.filter (linked R i), ((R j).m * ⟪(R j).a,x⟫) • (R j).a = kappa R i • x := by
  rw [← scalar p w hx,curvature]
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro j hj hn
  have ne : ¬ linked R i j := fun h => hn (mem_filter.mpr ⟨hj,h⟩)
  have he : ⟪(R j).a,x⟫ = 0 := by
    have hr : linked R j j := Relation.EqvGen.refl _
    exact inner_eq_zero_symm.mp (block_orthogonal ne hx hr.mem)
  rw [he,mul_zero,zero_smul]

end Curved
end
end PolarHeat.Deck
