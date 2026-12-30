/-
The midpoint lemma for any actual restricted presentation, at any simple two-period facet with a minimal curved representative.
-/
import PolarHeat.BisectorCover
import PolarHeat.CorootMinimal
import PolarHeat.IntrinsicSeparation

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

theorem Restricted.midpoint_normal (hi : InfinitelyOften K)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hm : InCell (corootSpan Q) z) : Deck.Normal Q z := by
  haveI := s.compact
  obtain ⟨g,_,he,hc,_,hp⟩ := q.presentation s
  haveI := g.discrete
  by_cases hn : z ∈ compactPeriods Q Λ
  · exact Bisector.flat_normal (Bisector.pure hm hn)
  obtain ⟨_,_,W,tr,_⟩ := Deck.sheets hc.central
  have u := q.upstairs s he le_sup_left tr
  haveI := k.volume.1
  obtain ⟨p⟩ := (hp k).spectral
  have hq := p.spectrum g.D
  have hr := cell_labels hc.central.periods ((h z).mpr (Or.inr rfl)).1 hm
  refine Bisector.cover h hn (u.mixed tr.sub (s.canonical k)) hr hq.regular.2 ?_
  rw [← hq.times]
  exact infinitely_iff.mp hi
end
end PolarHeat.Riemann
