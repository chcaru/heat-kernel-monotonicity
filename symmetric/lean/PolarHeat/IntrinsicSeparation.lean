/-
Infinitely many distinct good times force the full paired period decomposition on the manifold.
-/
import PolarHeat.IntrinsicUpstairs
import PolarHeat.SplitNecessity
import PolarHeat.PaperQuantifiers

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

include q in
theorem Restricted.sectors (hi : InfinitelyOften K) : Deck.Decomposition Q Λ := by
  haveI := s.compact
  obtain ⟨g,_,he,hc,ha,_⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,W,tr,_⟩ := Deck.sheets hc.central
  exact ha.split (Deck.periods_compact hc.central) (fun _ => q.upstairs s he le_sup_left tr)
    (s.canonical k) (infinitely_iff.mp hi)

include q in
theorem Restricted.coupled (h : ¬Deck.Decomposition Q Λ) :
    {t | Good K t}.Finite := by
  rw [← Set.not_infinite]
  exact fun hi => h (q.sectors s k (infinitely_iff.mpr hi))
end
end PolarHeat.Riemann
