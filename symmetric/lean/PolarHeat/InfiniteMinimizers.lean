/-
Section 9. Infinitely many minimizing geodesics force divergence at the sharp Gaussian scale.
-/
import PolarHeat.MidpointAsymptotic
import PolarHeat.MinimizingPaths
import PolarHeat.ShortSegments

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

open Real
theorem many_geodesics (a y : X) (hm : (routes a y).Infinite) :
    Tendsto (fun t : ℝ => t^halfDim E * exp (dist a y^2/(4*t)) * K t a y)
      (𝓝[>] 0) atTop := by
  obtain ⟨_,hr,hu⟩ := short_unique (E := E) (X := X)
  exact k.many_midpoints a y (routes.infinite hm hr hu)

end HeatKernel
end
end PolarHeat.Riemann
