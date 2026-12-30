/-
The distinguished factor is Euclidean, all other factors are simply connected compact irreducibles with finite symmetric center.
-/
import PolarHeat.PureLattice
import PolarHeat.SymmetricCenter

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CompactModel
variable (m : CompactModel X Q Λ)
attribute [local instance] CompactModel.metric MarkedProduct.metric
attribute [local instance] UniversalLeaf.metric

abbrev flatIndex (Q : ι → Factor V) (Λ : Submodule ℤ V) : Index Q Λ :=
  ⟨(curved Q)ᗮ,Or.inl rfl⟩

theorem euclidean :
    let u := m.leaf (flatIndex Q Λ)
    Isometry u.axis ∧ Function.Surjective u.axis := by
  rcases (m.leaf (flatIndex Q Λ)).shape with h|h
  · exact h.2
  obtain ⟨j⟩ := h.1.some
  have hx : (Q j.1).a ∈ (curved Q)ᗮ := j.2
  exact (m.central.nonzero j.1 (inner_self_eq_zero.mp
    (hx _ (Submodule.subset_span (Set.mem_range_self j.1))))).elim

theorem curved_leaf {i : Index Q Λ} (hi : i ≠ flatIndex Q Λ) :
    let u := m.leaf i
    RootConnected (rootsIn Q i.val) ∧ CompactSpace u.N ∧ Irreducible u.N ∧
    SimplyConnectedSpace u.N ∧ Marked u.N (rootsIn Q i.val)
      (corootSpan (rootsIn Q i.val)) u.axis ∧
      Finite (CentralAction.centerGroup u.symmetry) := by
  let u := m.leaf i
  rcases u.shape with h|h
  · obtain ⟨B,_,_,_,_,_,s,q,_⟩ := m.up
    obtain ⟨_,_,_,p,_⟩ := q.presentation s
    obtain he|⟨j,he⟩ := m.separated.piece p.central i.property
    · exact (hi (Subtype.ext he)).elim
    exact (h.1.false ⟨j,he.ge (linked.refl Q j).mem⟩).elim
  exact ⟨h.1,h.2.1,h.2.2.1,u.simple,h.2.2.2.1,
    u.action.finite_center (u.mirrors.transitive u.cover.upstairs) h.1.full⟩

end CompactModel
end
end PolarHeat.Riemann
