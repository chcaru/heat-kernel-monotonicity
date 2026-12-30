/-
All continuous maps over the base are central deck isometries, and all period translations occur.
-/
import PolarHeat.UniversalTranslations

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

theorem deck (f : m.Space → m.Space) :
    Continuous f ∧ (∀ x, m.map (f x) = m.map x) ↔
      ∃ z ∈ Λ, f = m.move z := by
  haveI := m.covering.upstairs.connected
  constructor
  · rintro ⟨hf,h⟩
    obtain ⟨z,hz,he⟩ := (m.orbits _ _).mp (h (m.chart 0))
    have hu := included m.central hz
    refine ⟨z,hz,m.covering.agree hf (m.center.iso z hu).continuous
      ⟨_,he.symm⟩ (fun x => ?_)⟩
    rw [h]
    exact ((m.orbits _ _).mpr ⟨z,hz,rfl⟩).symm
  rintro ⟨z,hz,rfl⟩
  exact ⟨(m.center.iso z (included m.central hz)).continuous,
    fun x => (m.orbits _ _).mpr ⟨z,hz,rfl⟩⟩

theorem commutes (f : m.Space → m.Space) (hf : Continuous f)
    (h : ∀ x, m.map (f x) = m.map x) {e : m.Space ≃ᵢ m.Space}
    (he : e ∈ transvections m.symmetry) (x) : e (f x) = f (e x) := by
  obtain ⟨z,hz,rfl⟩ := (m.deck _).mp ⟨hf,h⟩
  exact m.center.commutes (included m.central hz) he x

end CompactModel
end
end PolarHeat.Riemann
