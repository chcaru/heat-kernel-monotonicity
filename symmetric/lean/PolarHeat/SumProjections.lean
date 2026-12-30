/-
Resolve every flat vector into the orthogonal projections to its factors.
-/
import PolarHeat.PureComponent
import PolarHeat.SectorProjections

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

open Submodule
variable [FiniteDimensional ℝ V] (d : Decomposition R L)
include d

theorem Decomposition.resolves (x : V) :
    (∑ i : Piece R L, i.val.starProjection x) = x := by
  classical
  have hf : x ∈ ⨆ i : Piece R L, i.val := by rw [iSup_subtype,d.full]; trivial
  refine Submodule.iSup_induction _ (motive := fun v =>
      (∑ i : Piece R L, i.val.starProjection v) = v) hf ?_ ?_ ?_
  · intro i y hy
    rw [sum_eq_single i,starProjection_eq_self_iff.mpr hy]
    · intro j _ hj
      exact j.val.starProjection_apply_eq_zero_iff.mpr (fun _ hz =>
        d.orthogonal _ j.property _ i.property (fun h => hj (Subtype.ext h)) _ hz _ hy)
    simp
  · simp
  intro a b ha hb
  simp only [map_add,sum_add_distrib,ha,hb]

theorem Decomposition.assemble (a : ∀ i : Piece R L, i.val) (i : Piece R L) :
    i.val.orthogonalProjectionOnto (∑ j, (a j).val) = a i := by
  classical
  rw [map_sum,sum_eq_single i,project_mem]
  · intro j _ hj
    exact project_away (fun _ hz => d.orthogonal _ i.property _ j.property
      (fun h => hj (Subtype.ext h.symm)) _ hz _ (a j).property)
  simp

end
end PolarHeat.Deck
