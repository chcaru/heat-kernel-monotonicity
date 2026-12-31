/-
The universal product realizes the coroot lattice, also in the presence of a Euclidean factor.
-/
import PolarHeat.UniversalAxis
import PolarHeat.PullFlatLift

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

set_option maxHeartbeats 550000 in
theorem coroot_lift :
    ∃ t : X → X, Nonempty (FlatLift m.map (m.map ∘ m.chart) t (corootSpan Q)) := by
  obtain ⟨T,h⟩ := m.descends
  refine ⟨T.flip (m.map (m.chart 0)),⟨{
    covering := m.covering.localCover.2.1
    axis := m.chart
    continuous := m.chart_bound.continuous
    projects := fun _ => rfl
    same := m.chart_fibers
    through := ?_
    deck := ?_
    flip := m.symmetry (m.chart 0)
    cont_flip := (m.symmetry _).continuous
    twice := m.reflections.twice _
    fix := m.reflections.fix _
    action := h (m.chart 0) }⟩⟩
  · intro y hy
    obtain ⟨v,_,hv⟩ := m.through_zero y hy
    exact ⟨v,hv⟩
  intro y z he
  obtain ⟨v,hv,ha⟩ := (m.orbits y z).mp he.symm
  exact ⟨(m.center.isom (included m.central hv)).toHomeomorph,ha,
    fun a => (m.orbits _ _).mpr ⟨v,hv,rfl⟩⟩

end CompactModel
end
end PolarHeat.Riemann
