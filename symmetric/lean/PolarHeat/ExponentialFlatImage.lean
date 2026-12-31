/-
The exponential image of a subspace expressed solely by the initial-value problem.
-/
import PolarHeat.EndpointExistence
import PolarHeat.CurvatureFlat
import PolarHeat.FlatTorusImage

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable (E) in
def axisImage (x : X) (F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)) :=
  {y | ∃ v ∈ F, Endpoint E x v y}

end
end PolarHeat.Riemann
