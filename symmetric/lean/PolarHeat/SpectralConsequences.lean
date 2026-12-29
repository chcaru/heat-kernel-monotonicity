/-
Order and the coupled-quotient dichotomy with no separate spectral regularity or peak assumptions.
-/
import PolarHeat.CouplingTheorem
import PolarHeat.SpectralSpace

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

open PDE

variable {ι τ : Type} [Fintype ι] [Fintype τ] {R : ι → Factor V}
    {W : τ → V} {L : Submodule ℤ V} {G : ℝ → V → ℝ}
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {P : LocalFlats Y L} {K : ℝ → Y → Y → ℝ}

theorem SpectralSpace.order (p : SpectralSpace P ν K G) {F : Set (Mirror V)} {C : Set V}
    (h : Approximation F R (Function.uncurry G)) (A : Admissible F C R)
    (hz : (0 : V) ∈ region F) (hi : region F ⊆ C)
    (ha : ∀ v ∈ C, ∀ w ∈ C, 0 ≤ ⟪v,w⟫) (hw : ∀ w ∈ F, w.Allowed L)
    (t : ℝ) (ht : 0 < t) : StrictlyDecreases (K t) :=
  p.strict ht (h.radial A hz hi ha hw ht (p.regular.1.smooth t ht).continuous)

/-- Measure ν on the base is chosen so that the lift formula is a sum.
For probability measure on both spaces use the constant rescaling lemma. -/
theorem SpectralSpace.coupling [DiscreteTopology L]
    (base : SpectralSpace P ν K (liftedKernel k a f W))
    (cover : CoverEstimates M μ k σ a f)
    (p : Deck.Periods R L Q) (tr : Transversal L Q W) (h0 : ∃ i, W i = 0)
    (s : SheetExpansion Q R σ (translated k a f)) (hi : (timesOf K).Infinite) :
    Deck.Decomposition R L := by
  haveI : Nonempty Y := ⟨base.pole⟩
  have h : QuotientHeat P K M μ k σ a f W :=
    ⟨cover,base.regular.1,tr.periods,h0,fun t ht => ⟨1,one_pos,by simpa using base.profile t ht⟩⟩
  exact h.decomposition p tr s base.regular.2 hi
end
end PolarHeat
