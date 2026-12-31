/-
The symmetric part of the coordinate quadratic expression is the full covariant Hessian.
-/
import PolarHeat.MixedHessian
import PolarHeat.LeviUniqueness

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

variable {C : Connection E X}

theorem IsLevi.mixed (hc : IsLevi C) {f : X → ℝ} (hf : Twice E f)
    (u v : TangentSpace 𝓘(ℝ,E) p) :
    let B := Geometry.cov (chartForm p) (inChart E f p) (chartAt E p p)
    hessian C f p u v = (B u v + B v u) / 2 := by
  rw [hc.hessian_eq,formula hf]
  exact (Tensor.mixed (tensor_at E p) (positive_near p) (hf p) u v).symm

end Levi
end
end PolarHeat.Riemann
