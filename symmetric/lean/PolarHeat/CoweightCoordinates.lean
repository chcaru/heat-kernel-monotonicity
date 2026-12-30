/-
The coweight group is exactly the product of its component groups.
-/
import PolarHeat.SumProjections
import PolarHeat.FullCentralLattice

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

theorem project_weight (S : Submodule ℝ V) (hx : x ∈ coweights R) :
    S.orthogonalProjectionOnto x ∈ coweights (rootsIn R S) := by
  intro i
  rw [real_inner_comm,inner_orthogonalProjectionOnto_eq_of_mem_left,real_inner_comm]
  exact hx i.val

theorem Decomposition.coweight (_d : Decomposition R L) :
    x ∈ coweights R ↔ ∀ i : Piece R L, i.val.orthogonalProjectionOnto x ∈
      coweights (rootsIn R i.val) := by
  refine ⟨fun h _ => project_weight _ h,fun h i => ?_⟩
  let j : Piece R L := ⟨_,sector_in R L i⟩
  let k : Members R j.val := ⟨i,(together.refl R L i).mem⟩
  have ht := h j k
  rw [real_inner_comm,inner_orthogonalProjectionOnto_eq_of_mem_left,real_inner_comm] at ht
  exact ht

end
end PolarHeat.Deck
