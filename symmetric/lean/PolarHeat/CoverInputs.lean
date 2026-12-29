/-
From the off-cut one-term heat asymptotic and local estimates to all sheet laws.
-/
import PolarHeat.Alcove
import PolarHeat.LogDerivative
import PolarHeat.BranchComparison
import PolarHeat.SheetEstimates

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Bridge MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℝ → X → X → ℝ} {σ : ℝ → ℝ}
    [FiniteDimensional ℝ V] {Q : Submodule ℤ V} [DiscreteTopology Q]
    {M : LocalFlats X Q} {a : X} {f : V → X} {x v w : V}

structure CoverEstimates (M : LocalFlats X Q) (μ : Measure X) (k : ℝ → X → X → ℝ)
    (σ : ℝ → ℝ) (a : X) (f : V → X) : Prop where
  chart : RootChart M a f
  weight : ∀ t, 0 < t → 0 < σ t
  semigroup : ∀ x v w, Bridge.Semigroup μ k (pathIn f x v w)
  upper : ∀ x v w, Upper k (pathIn f x v w)
  localBounds : ∀ y, LocalBounds μ k σ a y
  half : ∀ x v w, HalfDerivative k a (pathIn f x v w)
  regular : ∀ y, ExtendsPast a y → ∃ P : ℝ, Tendsto
    (fun t => scale σ (energy a y) t * k t a y) (𝓝[>] 0) (𝓝 P)

namespace CoverEstimates

variable (h : CoverEstimates M μ k σ a f)
include h

omit h [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [FiniteDimensional ℝ V]
    [DiscreteTopology Q] in
lemma sheets (e : CoverEstimates M μ k σ a f) : SheetEstimates M μ k σ a f :=
  ⟨e.chart.chart,e.weight,e.semigroup,e.upper,e.localBounds,e.half,e.regular⟩

theorem branch (x v w : V) : Branch Q w x v
    (fun t => k t a (pathIn f x v w 0)) (fun t => 2*t * velocity k (pathIn f x v w) t a)
    (scale σ (‖x‖ ^ 2 / 2)) := by
  have sh := h.sheets.sheet x v w
  refine ⟨sh.positive,sh.far,sh.regular,?_,sh.variation⟩
  let c := pathIn f x v w
  have hk := h.semigroup x v w
  have hl := h.localBounds (c 0)
  intro he hn
  have hm : (midpoints a (c 0)).Infinite := by
    simpa [c,pathIn] using h.chart.many hn
  rw [← he,← h.sheets.value x v w]
  exact hl.diverges hk hm

end CoverEstimates
end
end PolarHeat
