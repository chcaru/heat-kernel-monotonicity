/-
The coupled quotient theorem in arbitrary volume normalization.
-/
import PolarHeat.VolumeScale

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

variable {ι τ : Type} [Fintype ι] [Fintype τ] {R : ι → PDE.Factor V}
    {W : τ → V} {L : Submodule ℤ V} {G : ℝ → V → ℝ}
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {P : LocalFlats Y L} {K : ℝ → Y → Y → ℝ} {C : ℝ}

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] [DiscreteTopology Q] in
theorem SpectralSpace.cover (base : SpectralSpace P ν K G)
    (est : CoverEstimates M μ k σ a f) (tr : Transversal L Q W)
    (h0 : ∃ i, W i = 0) (hc : 0 < C)
    (he : ∀ t, 0 < t → liftedKernel k a f W t = fun x => C * G t x) :
    QuotientHeat P K M μ k σ a f W ∧ TwiceRegular L (liftedKernel k a f W) := by
  refine ⟨⟨est,base.regular.1.multiply he,tr.periods,h0,?_⟩,base.regular.2.multiply he⟩
  intro t ht
  refine ⟨C,hc,?_⟩
  intro b g hg y
  simp only [base.profile t ht _ _ hg,he t ht]

theorem SpectralSpace.split [DiscreteTopology L] (base : SpectralSpace P ν K G)
    (est : CoverEstimates M μ k σ a f) (tr : Transversal L Q W)
    (h0 : ∃ i, W i = 0) (hc : 0 < C)
    (he : ∀ t, 0 < t → liftedKernel k a f W t = fun x => C * G t x)
    (p : Deck.Periods R L Q) (s : SheetExpansion Q R σ (translated k a f))
    (hi : (timesOf K).Infinite) : Deck.Decomposition R L := by
  haveI : Nonempty Y := ⟨base.pole⟩
  obtain ⟨h,r⟩ := base.cover est tr h0 hc he
  exact h.decomposition p tr s r hi
end
end PolarHeat
