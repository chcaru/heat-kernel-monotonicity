/-
The identity component of a compact subgroup, as an actual subgroup of the ambient rotations.
-/
import PolarHeat.ClosedStabilizer

open Filter
open scoped Topology

namespace PolarHeat.RotationGroup
noncomputable section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def component (K : Subgroup G) : Subgroup G :=
  (Subgroup.connectedComponentOfOne K).map K.subtype

lemma component_le (K : Subgroup G) : component K ≤ K := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

lemma compact_component (K : Subgroup G) [CompactSpace K] : CompactSpace (component K) := by
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_connectedComponent (x := (1 : K))).isCompact.image
    (continuous_subtype_val : Continuous (fun x : K => (x : G)))

lemma connected_component (K : Subgroup G) : ConnectedSpace (component K) := by
  apply isConnected_iff_connectedSpace.mp
  exact (isConnected_connectedComponent (x := (1 : K))).image _
    (continuous_subtype_val : Continuous (fun x : K => (x : G))).continuousOn

lemma component_curve (K : Subgroup G) {f : ℝ → G} (hf : Continuous f) (h : f 0 = 1)
    (hk : ∀ t, f t ∈ K) : f 1 ∈ component K := by
  let b : ℝ → K := fun t => ⟨f t,hk t⟩
  have hb : Continuous b := hf.subtype_mk _
  have he : (1 : K) ∈ Set.range b := ⟨0,Subtype.ext h⟩
  exact ⟨b 1,(isPreconnected_range hb).subset_connectedComponent he (Set.mem_range_self _),rfl⟩

end
end PolarHeat.RotationGroup
