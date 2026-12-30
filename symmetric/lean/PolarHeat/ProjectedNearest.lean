/-
Resolve the physical norm by orthogonal projection with the original metric on each flat.
-/
import PolarHeat.CorootCoordinates

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic Harmonic.Alcove

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

open Submodule
variable [FiniteDimensional ℝ V] {S : Submodule ℝ V}

variable [Fintype ι] (d : Decomposition R L)
include d

theorem Decomposition.norm (x : V) :
    ‖x‖^2 = ∑ i : Piece R L, ‖i.val.orthogonalProjectionOnto x‖^2 := by
  calc
    _ = ⟪∑ i : Piece R L, i.val.starProjection x,x⟫ :=
      by rw [d.resolves,real_inner_self_eq_norm_sq]
    _ = _ := by
      rw [sum_inner]
      exact sum_congr rfl (fun i _ => by
        rw [← real_inner_self_eq_norm_sq,inner_orthogonalProjectionOnto_eq_of_mem_left]
        rfl)

theorem Decomposition.nearest {v : ∀ i : Piece R L, i.val}
    (h : ∀ i, Nearest (corootSpan (rootsIn R i.val))
      (i.val.orthogonalProjectionOnto x) (v i)) :
    Nearest (corootSpan R) x (∑ i, (v i).val) := by
  refine ⟨d.coroot.mpr (fun i => by rw [d.assemble];exact (h i).1),fun z hz => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [d.norm,d.norm (x-z)]
  apply sum_le_sum
  intro i _
  rw [map_sub,map_sub,d.assemble]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((h i).2 _ (d.coroot.mp hz i))

end
end PolarHeat.Deck
