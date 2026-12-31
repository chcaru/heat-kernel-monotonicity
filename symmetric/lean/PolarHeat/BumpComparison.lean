/-
Pass the energy argument to the pole kernel, including all boundary derivatives.
-/
import PolarHeat.SourceJetLimit

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

variable [MeasurableSpace V] [BorelSpace V] {a : ℝ → ℝ}
    (c : Ordered.Coordinates m V)

theorem Restricted.energy_order (p : PanelTests c.axes Λ Q) :
    Ordered.Compared c.axes (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.tensor
  haveI := s.distance
  let o := q.expo 0
  let φ := q.expo ∘ q.J.axis
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), Ordered.Compared c.axes
      (fun t => action μ K (Seed.data μ o r) t ∘ φ) := by
    filter_upwards [Seed.smooth s (μ := μ) o] with r hr using q.bump_order s k c p
      (Seed.continuous μ o r) (Seed.mono k o r) hr
  intro t ht
  have h := s.seed_limit k o (q.smooth.comp q.J.axis.toContinuousLinearMap.contMDiff) ht
  constructor
  · intro x hx v hv
    exact le_of_tendsto (h x v).2 (he.mono fun _ hr => (hr t ht).1 x hx v hv)
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto (h y 0).1 (h x 0).1
      (he.mono fun _ hr => (hr t ht).2 x hx y hy hxy)
end
end PolarHeat.Riemann
