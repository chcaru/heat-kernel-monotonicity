/-
The infinitesimal generator of the normalized distance averages is exactly the intrinsic Laplacian, uniformly along heat trajectories.
-/
import PolarHeat.ActionFirstOrder
import PolarHeat.HomogeneousSteps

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

theorem walk_generator (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y) (hf : Twice E f) (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 ≤ s → ∀ p,
      |Walk.step μ t (action μ K f s) p - action μ K f s p -
        t * laplacian E (action μ K f s) p| ≤ t*ε := by
  filter_upwards [k.action_first_order hf (half_pos he),
    k.walk_step h hf.smooth.continuous (half_pos he)] with t ht hu s hs p
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hu s hs p),abs_le.mp (ht s hs p)]

end HeatKernel

end
end PolarHeat.Riemann
