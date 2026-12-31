/-
The solution of the Cauchy problem restricts to the component at all nonnegative times.
-/
import PolarHeat.FullCompactAction

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

open scoped ENNReal

variable [CompactSpace X] [CompactSpace Y] [Nonempty Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (d : FundamentalSolution E μ K) (k : HeatKernel E (portion μ p) L) {s t : ℝ}
include d k

theorem solve {f : X → ℝ} (hf : Continuous f) :
    Solution E (fun t y => action μ K f t (p y)) := by
  have he (r : ℝ) (hr : 0 ≤ r) :
      action μ K f r ∘ p = action (portion μ p) L (f ∘ p) r :=
    funext (h.operator d k f hr)
  have g := k.solves _ (hf.comp h.embedding.continuous)
  refine ⟨g.continuous.congr (fun b hb => h.operator d k f hb.1 b.2),?_,?_⟩
  · intro t ht
    change Twice E (action μ K f t ∘ p)
    rw [he _ ht.le]
    exact g.twice t ht
  intro t ht y
  change HasDerivAt _ (laplacian E (action μ K f t ∘ p) y) t
  rw [he _ ht.le]
  apply (g.equation t ht y).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr using h.operator d k f hr.le y

end Part

end Components
end
end PolarHeat.Riemann
