/-
On a homogeneous manifold one scalar normalization works for every pair of points, including cut pairs.
-/
import PolarHeat.UniformPoleEstimate
import PolarHeat.HeatIsometry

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

theorem homogeneous_estimate (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y) :
    ∃ m > 0, ∃ C > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p y,
      |K t p y * m - comparisonWeight (halfDim E) t (dist p y ^ 2)| ≤
        C*(t+dist p y ^ 2)*comparisonWeight (halfDim E) t (dist p y ^ 2) + t*t := by
  haveI := k.volume.1
  obtain ⟨a⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨G,F,Z,r,d,hg⟩ := moving (E := E) a
  obtain ⟨χ,S,b⟩ := hg.patch
  obtain ⟨m,hm,C,hC,he⟩ := b.pole_estimate k
  refine ⟨m,hm,C,hC,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht (hp : 0 < t) p y
  obtain ⟨e,ha⟩ := h y a
  haveI : Nonempty X := ⟨a⟩
  have hu := ht (e p)
  rw [← ha,e.dist_eq,← (k.invariant E e k).2 _ hp] at hu
  exact hu

end HeatKernel

end
end PolarHeat.Riemann
