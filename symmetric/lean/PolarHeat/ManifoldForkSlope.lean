/-
Exact evaluation of the logarithmic derivative on the manifold flat.
-/
import PolarHeat.SphereTrackDerivative
import PolarHeat.ManifoldCriticalShell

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

open Deck
variable {z v : V}
include q

open Real Geometry Module

theorem Restricted.fork_slope {i j l : ι} (h : Fork Q Λ i j l)
    (hL : Λ = allowed Q Λ) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    Tendsto (fun t => fderiv ℝ (log ∘ G t) (tip Q i j l) (along Q i j l))
      (𝓝[>] (0:ℝ)) (𝓝 ((Q i).m / 2 * (2*fSlope (1/3) - fSlope (2/3)))) := by
  classical
  obtain ⟨_,_,_,hc,_⟩ := q.presentation s
  have p := periods_compact hc.central
  have hl := h.location p hL
  have hb := (q.contact_logs s k hl).2 (along Q i j l)
    (fun c hh => (h.all_three p hL ((hl.points c).mp hh)).1)
  rwa [h.average_slope p hL hl] at hb
end
end PolarHeat.Riemann
