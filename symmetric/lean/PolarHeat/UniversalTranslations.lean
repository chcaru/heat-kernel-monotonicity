/-
The kernel of the induced map on universal translations is the original period lattice.
-/
import PolarHeat.UniversalCenter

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

theorem descends : ∃ T : Symmetries X,
    ∀ x y, m.map (m.symmetry x y) = T.flip (m.map x) (m.map y) := by
  obtain ⟨C,_,_,_,_,_,u,_⟩ := m.down
  obtain ⟨R⟩ := u.reflections
  haveI := u.compact
  exact ⟨R.metric,m.reflections.respects m.covering R.metric⟩

theorem preserves : PreservesFibers m.map m.symmetry := by
  obtain ⟨T,h⟩ := m.descends
  intro u x y
  rw [h,h,(T.isometry _).injective.eq_iff]

theorem transitive (x y : m.Space) : ∃ e ∈ transvections m.symmetry, e x = y :=
  m.reflections.transitive m.covering.upstairs x y

theorem periods : m.center.kernel m.map = Λ := by
  ext z
  constructor
  · intro hz
    have he := hz.2 (m.chart 0)
    rw [m.center.translates hz.1] at he
    exact (m.on_axis z).mp he
  exact fun hz => m.center.of_pole m.transitive m.preserves (included m.central hz)
    ((m.on_axis z).mpr hz)

theorem orbits : m.center.Fibers Λ m.map := by
  have h := m.center.all_fibers m.transitive m.preserves m.covering
  rwa [m.periods] at h

end CompactModel
end
end PolarHeat.Riemann
