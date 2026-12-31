/-
The unscaled geodesic endpoint relation, using the chart geodesic equation and the actual initial tangent vector.
-/
import PolarHeat.AffineGeodesicCriterion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

def Endpoint (x : X) (v : TangentSpace 𝓘(ℝ,E) x) (y : X) : Prop :=
  ∃ γ : ℝ → X, Affine.GeodesicEquation E γ ∧ γ 0 = x ∧
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ 0 1 = v ∧ γ 1 = y

end
end PolarHeat.Riemann
