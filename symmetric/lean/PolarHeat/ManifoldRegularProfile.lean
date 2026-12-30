/-
Regularity and good times directly in the reader flat coordinates.
-/
import PolarHeat.ManifoldContactLogs
import PolarHeat.CutFinite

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

theorem Restricted.regular_profile :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    RegularKernel Λ G ∧ timesOf K = good Λ G := by
  haveI := s.compact
  obtain ⟨g,ha,he,_,_,hp⟩ := q.presentation s
  haveI := k.volume.1
  obtain ⟨p⟩ := (hp k).spectral
  have h := p.spectrum g.D
  have heq : onFlat g.T K = fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w)) := by
    funext t w
    rw [onFlat,ha,he]
    rfl
  rw [← heq]
  exact ⟨h.regular.1,h.times⟩
end
end PolarHeat.Riemann
