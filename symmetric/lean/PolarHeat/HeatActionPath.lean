/-
Bundle the forward heat evolution as a continuous path in the supremum norm.
-/
import PolarHeat.ActionGenerator
import PolarHeat.UniformPacking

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

def path (_k : HeatKernel E μ K) (f : X → ℝ) : ℝ → C(X,ℝ) := Vary.pack (action μ K f)

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] [CompactSpace X] in
lemma path_eq (hf : Continuous f) (ht : 0 ≤ t) : ⇑(k.path f t) = action μ K f t := by
  unfold path Vary.pack
  rw [dif_pos ((k.solves f hf).slice ht)]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [BorelSpace X] [CompactSpace X] in
theorem path_continuous (hf : Continuous f) : ContinuousOn (k.path f) (Set.Ici 0) := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  exact (k.solves f hf).continuous.congr fun z hz =>
    congrFun (k.path_eq hf hz.1) z.2

end HeatKernel

end
end PolarHeat.Riemann
