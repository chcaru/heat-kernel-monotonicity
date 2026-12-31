/-
The trace Laplacian pulls back on each component. This comparison is local in the metric coefficients and function values.
-/
import PolarHeat.OpenPartConstruction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

theorem function_germ (f : X → ℝ) (y : Y) :
    inChart E (f ∘ p) y =ᶠ[𝓝 (chartAt E y y)] inChart E f (p y) := by
  filter_upwards [(chartAt E y).open_target.mem_nhds ((chartAt E y).map_source
    (mem_chart_source E y))] with z hz using congrArg f (h.backward y z hz)

theorem twice_at (f : X → ℝ) (y : Y) :
    ContDiffAt ℝ 2 (inChart E (f ∘ p) y) (chartAt E y y) ↔
      ContDiffAt ℝ 2 (inChart E f (p y)) (chartAt E (p y) (p y)) := by
  have h₀ : chartAt E y y = chartAt E (p y) (p y) := congrFun (h.forward y) y
  rw [← h₀]
  exact ⟨fun t => t.congr_of_eventuallyEq (h.function_germ _ _).symm,
    fun t => t.congr_of_eventuallyEq (h.function_germ _ _)⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Y => TangentSpace 𝓘(ℝ,E) x)]

theorem laplace (f : X → ℝ) (y : Y) :
    laplacian E (f ∘ p) y = laplacian E f (p y) := by
  have he : chartForm y =ᶠ[𝓝 (chartAt E y y)] chartForm (p y) := by
    filter_upwards [(chartAt E y).open_target.mem_nhds ((chartAt E y).map_source
      (mem_chart_source E y))] with z hz using h.form y z hz
  have h₀ : chartAt E y y = chartAt E (p y) (p y) := congrFun (h.forward y) y
  have hy := positive_chart ((chartAt E y).map_source (mem_chart_source E y))
  have hx := positive_chart ((chartAt E (p y)).map_source (mem_chart_source E (p y)))
  rw [trace_at,trace_at,← (frame_resolves E y).delta hy,
    ← (frame_resolves E (p y)).delta hx,delta_congr _ (h.function_germ f y)]
  simp only [Geometry.delta,Geometry.cov,he.fderiv_eq,he.eq_of_nhds,← h₀]

end Part

end Components
end
end PolarHeat.Riemann
