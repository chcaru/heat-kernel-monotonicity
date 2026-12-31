/-
Curvature by extending arbitrary tangent vectors and taking a commutator.
-/
import PolarHeat.LeviCurvature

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

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

variable {C : Connection E X} {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}

open FiberBundle

def fieldCurvature (C : Connection E X) (p : X) (u v w : TangentSpace 𝓘(ℝ,E) p) :
    TangentSpace 𝓘(ℝ,E) p :=
  let U := extend E u
  let V := extend E v
  let W := extend E w
  C (fun t => C W t (V t)) p u - C (fun t => C W t (U t)) p v -
    C W p (mlieBracket 𝓘(ℝ,E) U V p)

theorem IsLevi.evaluation (hc : IsLevi C) (u v w : TangentSpace 𝓘(ℝ,E) p) :
    fieldCurvature C p u v w = curvatureAt E p u v w := by
  have hw : TwiceAt (extend E w) p := contMDiffAt_extend 𝓘(ℝ,E) E w
  have h := hc.curvature (mdifferentiableAt_extend 𝓘(ℝ,E) E u)
    (mdifferentiableAt_extend 𝓘(ℝ,E) E v) hw
  simp only [extend_apply_self] at h
  exact h

end Levi
end
end PolarHeat.Riemann
