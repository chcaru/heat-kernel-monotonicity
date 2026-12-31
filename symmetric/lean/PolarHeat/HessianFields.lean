/-
A coordinate-free Hessian. Its value is independent of how the tangent vector is extended, and the two slots are symmetric.
-/
import PolarHeat.ConnectionHessian
import PolarHeat.TorsionFree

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

open FiberBundle
variable {f : X → ℝ}

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem formula (hf : Twice E f) (u v : TangentSpace 𝓘(ℝ,E) p) :
    hessian (cov E X) f p u v =
      second (inChart E f p) (chartAt E p p) u v -
        fderiv ℝ (inChart E f p) (chartAt E p p)
          (symbols (chartForm (E:=E) p) (chartAt E p p) u v) := by
  rw [hessian,field_formula hf (mdifferentiableAt_extend 𝓘(ℝ,E) E v),
    extend_apply_self]

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem independent (hf : Twice E f) (hy : FieldAt Y p) (u : TangentSpace 𝓘(ℝ,E) p) :
    fieldHess (cov E X) f p u Y = hessian (cov E X) f p u (Y p) := by
  rw [field_formula hf hy,formula hf]

theorem symmetric (hf : Twice E f) (u v : TangentSpace 𝓘(ℝ,E) p) :
    hessian (cov E X) f p u v = hessian (cov E X) f p v u := by
  rw [formula hf,formula hf,symbols_symmetric (tensor_at E p) (positive_near p)]
  exact congrArg (· - _) ((hf p).isSymmSndFDerivAt (by simp) u v)

end Levi
end
end PolarHeat.Riemann
