/-
Split the coroot lattice in both directions, including the distinguished zero-dimensional sector.
-/
import PolarHeat.CoweightCoordinates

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

variable (d : Decomposition R L)
include d

omit d [FiniteDimensional ℝ V] in
theorem coroot_subtype {x : S} (hx : x ∈ corootSpan (rootsIn R S)) :
    x.val ∈ corootSpan R := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact coroot_le.mp (le_refl (corootSpan R)) i.val
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul n _ _ ha => exact Submodule.smul_mem _ n ha

theorem Decomposition.coroot [Fintype ι] :
    x ∈ corootSpan R ↔ ∀ i : Piece R L, i.val.orthogonalProjectionOnto x ∈
      corootSpan (rootsIn R i.val) := by
  refine ⟨fun h i => ?_,fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      rcases d.separates i j with he|he
      · let a : Members R i.val := ⟨j,he⟩
        let y := corootOf (rootsIn R i.val a).a
        change i.val.orthogonalProjectionOnto y.val ∈ _
        rw [project_mem]
        exact subset_span (Set.mem_range_self a)
      have hm : corootOf (R j).a ∈ i.valᗮ := Submodule.smul_mem _ _ he
      rw [project_away hm]
      exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul n _ _ ha => rw [map_zsmul]; exact Submodule.smul_mem _ n ha
  rw [← d.resolves x]
  exact Submodule.sum_mem _ (fun i _ => coroot_subtype (h i))

end
end PolarHeat.Deck
