/-
The normalized small-time cut derivative on a compact symmetric manifold in its original exponential coordinates.
-/
import PolarHeat.MixedCutRate
import PolarHeat.IntrinsicUpstairs
import PolarHeat.FlatKernelFacts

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

variable {H : Submodule ℤ V} {i j : ι} {ξ : V}

theorem Restricted.cut_rate (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let ξ := Deck.part Q z i
    Tendsto (fun t => 2*t * fderiv ℝ (log ∘ G t) (cutPoint z ξ) (z-ξ))
      (𝓝[>] (0:ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖^2))) := by
  haveI := s.compact
  obtain ⟨g,ha,he,hc,_,hp⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨_,_,W,tr,_⟩ := Deck.sheets hc.central
  have u := q.upstairs s he le_sup_left tr
  haveI := k.volume.1
  obtain ⟨p⟩ := (hp k).spectral
  have ht := (p.spectrum g.D).regular.1
  have hm := u.mixed tr.sub (s.canonical k)
  have eq : onFlat g.T K = fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w)) := by
    funext t w
    rw [onFlat,ha,he]
    rfl
  rw [eq] at ht hm
  have h := q.flat_facts s k
  exact hm.cut_rate (periods_compact hc.central) hz hq hi hl ht
    (fun _ ht => (h _ ht).1) (fun _ ht => (h _ ht).2.2)
end
end PolarHeat.Riemann
