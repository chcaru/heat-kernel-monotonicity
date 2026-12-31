/-
The connection is metric compatible in Mathlib. Use the tangent metric at each point as the fiber inner product.
-/
import PolarHeat.DerivativeOfInner

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem metric :
    @CovariantDerivative.IsMetricCompatible E _ _ E _ 𝓘(ℝ,E) X _ _ E _ _ (TangentSpace 𝓘(ℝ,E)) _
    (fun x : X => inferInstanceAs (NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x)))
    (fun x : X => inferInstanceAs (InnerProductSpace ℝ (TangentSpace 𝓘(ℝ,E) x))) _ (cov E X)
      _ _ _ _ := by
  apply (@CovariantDerivative.isMetricCompatible_iff E _ _ E _ 𝓘(ℝ,E) X _ _ E _ _ (TangentSpace 𝓘(ℝ,E)) _
    (fun x : X => inferInstanceAs (NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x)))
    (fun x : X => inferInstanceAs (InnerProductSpace ℝ (TangentSpace 𝓘(ℝ,E) x))) _ (cov E X)
    _ _ _ _ _).mpr
  intro p U Y Z _ hy hz
  exact derivative_inner hy hz (U p)

end Levi
end
end PolarHeat.Riemann
