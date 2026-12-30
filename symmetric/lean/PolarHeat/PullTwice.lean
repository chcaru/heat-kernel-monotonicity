/-
Spatial regularity of a classical solution in arbitrary smooth parameters.
-/
import PolarHeat.ParameterLaplacian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

omit [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma Twice.comp {f : X → ℝ} (h : Twice E f) (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ) :
    ContDiff ℝ 2 (f ∘ φ) := by
  refine contDiff_iff_contDiffAt.mpr fun a => ?_
  have hc : (f ∘ φ) =ᶠ[𝓝 a] (inChart E f (φ a)) ∘ Parameters.localMap E φ (φ a) := by
    filter_upwards [(s a).continuousAt.eventually ((chartAt E _).open_source.mem_nhds
      (mem_chart_source E (φ a)))] with y hy using congrArg f ((chartAt E (φ a)).left_inv hy).symm
  exact ((h (φ a)).comp a ((Parameters.smooth s (mem_chart_source E (φ a))).of_le
    (by decide))).congr_of_eventuallyEq hc
end
end PolarHeat.Riemann
