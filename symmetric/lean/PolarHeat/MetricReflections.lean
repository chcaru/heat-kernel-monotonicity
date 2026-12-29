/-
Construct the metric symmetries, uniform short uniqueness and joining from a symmetric manifold.
-/
import PolarHeat.SymmetryGraph
import PolarHeat.SymmetryReversal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Reflection

/-- Point symmetries with the same representatives in the tangent and metric descriptions. -/
structure Reflections (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] where
  s : X → X ≃ᵢ X
  point : ∀ x, AtPoint E x (s x)
  joined : Joined X
  r : ℝ
  positive : 0 < r
  unique : ShortUnique X r
  reverse : ∀ x, Reverse x r (s x)

def Reflections.metric [CompactSpace X] (A : Reflections E X) : Symmetries X where
  flip x := A.s x
  isometry x := (A.s x).isometry
  varies y := (continuous_apply y).comp
    (varies _ A.reverse A.joined A.positive A.unique)
  r := A.r
  positive := A.positive
  unique := A.unique
  opposite x := (A.reverse x).law

theorem Symmetric.reflections (h : Symmetric E X) : Nonempty (Reflections E X) := by
  haveI := h.manifold
  haveI := h.distance
  haveI := h.tensor
  haveI := h.compact
  obtain ⟨r,hr,hu,ho⟩ := opposite_radius (E := E) (X := X)
  choose s hs using h.symmetries
  exact ⟨⟨s,hs,segments E,r,hr,hu,fun x =>
    ⟨(s x).isometry,fun y => ho x y _ (hs x)⟩⟩⟩

theorem Symmetric.metrics (h : Symmetric E X) : Joined X ∧ Nonempty (Symmetries X) := by
  haveI := h.compact
  obtain ⟨A⟩ := h.reflections
  exact ⟨A.joined,⟨A.metric⟩⟩

end
end PolarHeat.Riemann
