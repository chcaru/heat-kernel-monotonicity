/-
Exact equality of the heat operator with the trace of the covariant Hessian in every orthonormal tangent basis.
-/
import PolarHeat.HessianFields
import PolarHeat.KoszulDiagonal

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

attribute [local instance] tangentFinite

theorem trace {ι : Type} [Fintype ι] {f : X → ℝ} (hf : Twice E f) (p : X)
    (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) p)) :
    laplacian E f p = ∑ i, hessian (cov E X) f p (a i) (a i) := by
  let G := chartForm (E:=E) p
  let x := chartAt E p p
  let b : ι → E := fun i => a i
  have hp : Positive (G x) := (positive_near (E:=E) p).self_of_nhds
  have hb : Resolves (G x) b := by
    intro v
    simp only [b,G,x,chartForm_eq,Riemann.metric,inverse_chart_differential]
    rw [(chartAt E p).left_inv (mem_chart_source E p)]
    exact a.sum_repr' v
  rw [trace_at]
  let H := Geometry.hess G (frame E p) (inChart E f p) x
  refine ((frame_resolves E p).trace_eq hb hp.symm H).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [formula hf]
  exact hess_diagonal hp (frame_resolves E p) (inChart E f p) (b i)

end Levi
end
end PolarHeat.Riemann
