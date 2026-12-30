/-
Conditions on the finite flat action cut out compact subsets of the normalizer.
-/
import PolarHeat.FiniteNormalizer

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

variable {M}
namespace Isotropy
variable (G : M.Isotropy)

variable [FiniteDimensional ℝ T] {F : Submodule ℝ T} (h : M.Flat F)

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]
include h

theorem compact_predicate (P : (H →L[ℝ] H) → Prop)
    (hs : ∀ U ∈ (G.normalizer F).carrier, ∀ V ∈ (G.normalizer F).carrier,
      (∀ x : F, M.action U x = M.action V x) → P U → P V) :
    IsCompact {U ∈ (G.normalizer F).carrier | P U} := by
  let f := fun U : H →L[ℝ] H => fun x : F => M.action U x
  have hf : Continuous f := continuous_pi fun x => M.continuous_action x
  let D := {U ∈ (G.normalizer F).carrier | P U}
  have ht : (f '' D).Finite :=
    ((G.finite_action h).image (fun g => fun x => g x)).subset (by
      rintro _ ⟨U,hU,rfl⟩
      exact ⟨_,⟨U,hU.1,rfl⟩,rfl⟩)
  have he : D = (G.normalizer F).carrier ∩ f ⁻¹' (f '' D) := by
    ext V
    refine ⟨fun hV => ⟨hV.1,_,hV,rfl⟩,?_⟩
    rintro ⟨hv,U,hU,e⟩
    exact ⟨hv,hs U hU.1 V hv (congrFun e) hU.2⟩
  change IsCompact D
  rw [he]
  exact (G.normalizer F).compact.inter_right (ht.isClosed.preimage hf)
end Isotropy
end SymmetricPair
end
end PolarHeat
