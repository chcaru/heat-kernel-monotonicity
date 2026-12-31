/-
Evaluation of the heat evolution at a fixed point is a bounded linear functional on continuous data, including at time zero.
-/
import PolarHeat.HeatActionPath

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real
namespace HeatKernel
include k

variable {s t ε : ℝ}

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    in
theorem functional (ht : 0 ≤ t) (y : X) :
    ∃ L : C(X,ℝ) →L[ℝ] ℝ, ∀ f : C(X,ℝ), L f = action μ K f t y := by
  haveI := k.volume.1
  rcases ht.eq_or_lt with rfl|ht
  · exact ⟨ContinuousMap.evalCLM ℝ y,fun f => by simp [action]⟩
  refine ⟨(innerSL ℝ (k.signal t y)).comp (ContinuousMap.toLp 2 μ ℝ),fun f => ?_⟩
  rw [ContinuousLinearMap.comp_apply,innerSL_apply_apply,signal,integral_inner,
    action,if_neg ht.ne']
  simp_rw [k.section_apply ht]

end HeatKernel

end
end PolarHeat.Riemann
