/-
The distant-contribution estimate at every covariant order, uniformly through cut loci.
-/
import PolarHeat.ChartTensorDecay
import PolarHeat.SharpEstimate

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
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace HeatKernel
open Real Stencil
include k

open Geometry.Tensor

theorem distant (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y x,
      covariantNorm E (K t y) n x ≤ exp ((δ-dist y x^2)/(4*t)) := by
  obtain ⟨_,_,h⟩ := compact_bound (l := 𝓝[>] (0:ℝ)) (X := X)
    (Q := fun _ t x => ∀ y, covariantNorm E (K t y) n x ≤ exp ((δ-dist y x^2)/(4*t)))
    (fun _ _ _ _ _ _ h => h) (fun p => by
      obtain ⟨S,hs,he⟩ := k.tensor_near p n δ hd
      exact ⟨S,hs,1,one_pos,he⟩)
  exact h.mono fun _ ht y x => ht x y

end HeatKernel
end
end PolarHeat.Riemann
