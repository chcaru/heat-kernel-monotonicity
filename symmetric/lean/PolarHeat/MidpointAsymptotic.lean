/-
The rescaled kernel diverges when the set of minimizing midpoints is infinite.
-/
import PolarHeat.CompactLower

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

open Bridge Real
theorem many_midpoints (a y : X) (hm : (midpoints a y).Infinite) :
    Tendsto (fun t : ℝ => t^halfDim E * exp (dist a y^2/(4*t)) * K t a y)
      (𝓝[>] 0) atTop := by
  haveI := k.volume.1
  have hi := (k.midpoint_bounds a y).diverges (k.stationary a) hm
  simpa only [scale,Bridge.energy,show ∀ t : ℝ, dist a y^2/2/(2*t) =
    dist a y^2/(4*t) by intro t; ring] using hi

end HeatKernel
end
end PolarHeat.Riemann
