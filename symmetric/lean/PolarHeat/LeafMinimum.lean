/-
On every lifted leaf distance in the flat minimizes Euclidean length modulo its coroot lattice.
-/
import PolarHeat.UniversalLeaf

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

theorem Marked.nearest (m : Marked X Q Λ a) (x y : V) :
    ∃ z, Nearest Λ (x-y) z ∧ dist (a x) (a y) = ‖x-y-z‖ := by
  obtain ⟨B,_,_,_,_,_,s,q,rfl⟩ := m
  obtain ⟨g,_,he,_⟩ := q.presentation s
  rw [← he,dist_comm]
  obtain ⟨z,hz,e⟩ := g.M.nearest (g.complete y) (x-y)
  rw [add_sub_cancel] at e
  exact ⟨z,hz,e⟩

attribute [local instance] UniversalLeaf.metric

theorem UniversalLeaf.nearest (u : UniversalLeaf X Q a) (x y : V) :
    ∃ z, Nearest (corootSpan Q) (x-y) z ∧ dist (u.axis x) (u.axis y) = ‖x-y-z‖ := by
  rcases u.shape with h|h
  · haveI := h.1
    rw [empty_span]
    refine ⟨0,⟨Submodule.zero_mem _,fun z hz => by rw [show z = 0 from hz]⟩,?_⟩
    rw [h.2.1.dist_eq,dist_eq_norm,sub_zero]
  exact h.2.2.2.1.nearest x y
end
end PolarHeat.Riemann
