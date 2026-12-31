/-
The classical heat action commutes with the Laplacian for all twice continuously differentiable data.
-/
import PolarHeat.HeatColumnDerivative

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

theorem action_derivative (hf : Twice E f) (ht : 0 < t) (p : X) :
    HasDerivAt (fun s => action μ K f s p) (action μ K (laplacian E f) t p) t := by
  have he (g : X → ℝ) {s} (hs : 0 < s) :
      action μ K g s p = ∫ y, K s y p * g y ∂μ := by
    rw [action,if_neg hs.ne']
    exact integral_congr_ae (Eventually.of_forall fun y => congrArg (· * g y) (k.balance _ hs p y))
  rw [he _ ht]
  apply (k.column_derivative hf ht p).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr using he _ hr

theorem commute_laplacian (hf : Twice E f) (hs : 0 ≤ s) :
    laplacian E (action μ K f s) = action μ K (laplacian E f) s := by
  rcases hs.eq_or_lt with rfl|hs
  · have he (g : X → ℝ) : action μ K g 0 = g := by funext y; simp [action]
    rw [he,he]
  funext p
  exact ((k.solves f hf.smooth.continuous).equation _ hs p).unique (k.action_derivative hf hs p)

end HeatKernel

end
end PolarHeat.Riemann
