/-
The descended Euclidean slice is isometric to the period quotient and obeys its complete dichotomy.
-/
import PolarHeat.FlatLabel

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {X : Type} [MetricSpace X] {U : Type} [MetricSpace U]
    {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {s t : Piece R L}


namespace Presentation.FlatLabel

variable {p : Presentation X U R L Y} (c : p.FlatLabel s) (d : Decomposition R L)
    [DiscreteTopology L] [FiniteDimensional ℝ V]

include c d in
theorem quotient : Nonempty (p.Component s ≃ᵢ Flat (periodsIn L s.val)) := by
  haveI : DiscreteTopology (periodsIn L s.val) := periodsIn_discrete _
  have hp : Function.Surjective (proj (periodsIn L s.val)) :=
    QuotientAddGroup.mk'_surjective _
  refine compare_quotients (Y := Flat (periodsIn L s.val)) (p.onto s) (hp.comp c.e.surjective) ?_
  intro a b
  have h := p.dist_quotient d s a b
  rw [c.costs] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    (h.unique (flat_distance _ (c.e a) (c.e b)))

include c d in
theorem classify [CompactSpace X] :
    Dichotomy (p.Component s) (FlatPiece (p.Component s)) := by
  haveI := p.compact d s
  haveI : Nonempty (p.Component s) := ⟨p.image s (p.origin s)⟩
  obtain ⟨e⟩ := c.quotient d
  haveI := e.toHomeomorph.compactSpace
  haveI : IsZLattice ℝ (periodsIn L s.val) := full_of_compact
  obtain ⟨K,hk,hd⟩ := flat_dichotomy e
  refine ⟨K,hk,fun h => (hk.classify h.order).positive trivial,?_⟩
  intro hn
  exact hd.negative (fun h => hn ⟨s.val,inferInstance,inferInstance,inferInstance,periodsIn L s.val,inferInstance,inferInstance,h,⟨e⟩⟩)

end Presentation.FlatLabel
end
end PolarHeat.Deck
