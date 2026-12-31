/-
The second covariant derivative on scalar functions from a covariant derivative on the tangent bundle.
-/
import PolarHeat.ChartedSecondAction
import PolarHeat.BundledConnection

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

abbrev Connection (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] :=
  CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) (M:=X))

def fieldHess (C : Connection E X) (f : X → ℝ) (p : X)
    (u : TangentSpace 𝓘(ℝ,E) p) (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) : ℝ :=
  mvfderiv 𝓘(ℝ,E) (fun t => mvfderiv 𝓘(ℝ,E) f t (Y t)) p u -
    mvfderiv 𝓘(ℝ,E) f p (C Y p u)

def hessian (C : Connection E X) (f : X → ℝ) (p : X) (u v : TangentSpace 𝓘(ℝ,E) p) :=
  fieldHess C f p u (FiberBundle.extend E v)

variable {f : X → ℝ}

theorem field_formula (hf : Twice E f) (hy : FieldAt Y p) (u : TangentSpace 𝓘(ℝ,E) p) :
    fieldHess (cov E X) f p u Y =
      second (inChart E f p) (chartAt E p p) u (Y p) -
        fderiv ℝ (inChart E f p) (chartAt E p p)
          (symbols (chartForm (E:=E) p) (chartAt E p p) u (Y p)) := by
  have hd := (scalar ((hf.smooth p).mdifferentiableAt (by decide))).2
  have he := DFunLike.congr_fun hd (cov E X Y p u)
  rw [fieldHess,second_action hf hy,← show fderiv ℝ (inChart E f p) (chartAt E p p)
    (cov E X Y p u) = mvfderiv 𝓘(ℝ,E) f p (cov E X Y p u) from he,cov_apply,map_add]
  ring

end Levi
end
end PolarHeat.Riemann
