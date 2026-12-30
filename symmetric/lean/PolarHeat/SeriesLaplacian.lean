/-
Termwise passage of the intrinsic Laplacian with the full coordinate Hessian.
-/
import PolarHeat.SeriesHessian
import PolarHeat.IntrinsicLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {f : X → ℝ}

attribute [local instance] tangentFinite

variable {ι : Type} {F : ι → X → ℝ} {x : X}

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem laplacian_series (h : JetSum (fun i => inChart E (F i) x)
    (inChart E f x) (chartAt E x x)) :
    HasSum (fun i => laplacian E (F i) x) (laplacian E f x) := by
  let a := chartAt E x x
  have he (v : E) := (ContinuousLinearMap.apply ℝ ℝ v).hasSum h.first
  have hd (v w : E) : HasSum (fun i => second (inChart E (F i) x) a v w)
      (second (inChart E f x) a v w) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasSum
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasSum h.second)
  unfold laplacian
  exact hasSum_sum fun j _ =>
    (hd (frame E x j) (frame E x j)).sub (hasSum_sum fun k _ =>
      (he (frame E x k)).mul_left (connection E x (frame E x j) (frame E x k)))
end
end PolarHeat.Riemann
