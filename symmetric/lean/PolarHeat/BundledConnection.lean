/-
The coordinate formula defines a covariant derivative on the tangent bundle in Mathlib.
-/
import PolarHeat.CoordinateLeibniz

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

def cov (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type) [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] :
    CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) (M:=X)) where
  toFun := connection
  isCovariantDerivativeOnUniv := {
    add := fun h k _ => add h k
    leibniz := fun h k _ => leibniz h k }

theorem cov_apply (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (v : TangentSpace 𝓘(ℝ,E) p) :
    cov E X Y p v =
      (fderiv ℝ (coord p Y) (chartAt E p p) v +
      symbols (chartForm (E:=E) p) (chartAt E p p) v (Y p) : E) := rfl

end Levi
end
end PolarHeat.Riemann
