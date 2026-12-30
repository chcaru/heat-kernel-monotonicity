/-
Compact subgroups of the pole stabilizer and their identity components.
-/
import PolarHeat.IsotropyAction
import PolarHeat.IdentityComponents

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

/-- A closed subgroup of the isotropy at the pole. -/
structure Isotropy where
  carrier : Set (H →L[ℝ] H)
  subset : carrier ⊆ M.K
  compact : IsCompact carrier
  one : 1 ∈ carrier
  mul : ∀ {U V}, U ∈ carrier → V ∈ carrier → U*V ∈ carrier
  inv : ∀ {U}, U ∈ carrier → star U ∈ carrier

def fullK : M.Isotropy := ⟨M.K,Subset.rfl,M.K_compact,M.K_one,
  fun a b => M.K_mul a b,fun a => M.K_inv a⟩

variable {M}
namespace Isotropy
variable (G : M.Isotropy)

def component : M.Isotropy where
  carrier := connectedComponentIn G.carrier 1
  subset := (connectedComponentIn_subset _ _).trans G.subset
  compact := by
    haveI := isCompact_iff_compactSpace.mp G.compact
    rw [connectedComponentIn_eq_image G.one]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  one := mem_connectedComponentIn G.one
  mul := by
    intro U V hu hv
    let C := connectedComponentIn G.carrier 1
    have hc : IsPreconnected C := isPreconnected_connectedComponentIn
    have he := mem_connectedComponentIn G.one
    apply ((hc.prod hc).image (fun z => z.1 * z.2) (by fun_prop)).subset_connectedComponentIn
      (show 1 ∈ _ from ⟨(1,1),⟨he,he⟩,one_mul _⟩) _ ⟨(U,V),⟨hu,hv⟩,rfl⟩
    exact image_subset_iff.mpr fun z hz =>
      G.mul (connectedComponentIn_subset _ _ hz.1) (connectedComponentIn_subset _ _ hz.2)
  inv := by
    intro U hu
    have hc : IsPreconnected (connectedComponentIn G.carrier 1) :=
      isPreconnected_connectedComponentIn
    apply (hc.image star continuous_star.continuousOn).subset_connectedComponentIn
      ⟨1,mem_connectedComponentIn G.one,star_one _⟩ _ ⟨U,hu,rfl⟩
    exact image_subset_iff.mpr fun z hz => G.inv (connectedComponentIn_subset _ _ hz)

theorem sub : G.component.carrier ⊆ G.carrier := connectedComponentIn_subset _ _

theorem conn : IsPreconnected G.component.carrier := isPreconnected_connectedComponentIn

theorem path (h : ∀ t, flow A t ∈ G.carrier) (t : ℝ) : flow A t ∈ G.component.carrier := by
  have hc : Continuous (flow A) := continuous_iff_continuousAt.mpr fun s =>
    (tangent A s).continuousAt
  exact (isPreconnected_range hc).subset_connectedComponentIn
    ⟨0,start _⟩ (range_subset_iff.mpr h) (mem_range_self t)

end Isotropy
end SymmetricPair
end
end PolarHeat
