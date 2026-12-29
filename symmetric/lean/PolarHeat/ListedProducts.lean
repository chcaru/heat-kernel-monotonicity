/-
Sufficiency in any finite metric product. The analytic hypotheses refer to the individual factors.
-/
import PolarHeat.FactorAnalysis

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


structure FactorTheory (X : Type) [MetricSpace X] : Prop where
  analysis : ∀ {τ : Type} [Fintype τ] {Y : τ → Type} [∀ i, MetricSpace (Y i)],
    MetricProduct X Y → ∀ i, StandardAnalysis (Y i)
  round : ∀ {τ : Type} [Fintype τ] {Y : τ → Type} [∀ i, MetricSpace (Y i)],
    MetricProduct X Y → ∀ i, Round.Joint (Y i) → PairCoordinates (Y i)

variable [Nonempty X] [CompactSpace X]

theorem FactorTheory.positive (b : FactorTheory X) (h : SpaceList X) : Dichotomy X True := by
  obtain ⟨τ,t,Y,m,P,h⟩ := h
  haveI : ∀ i, CompactSpace (Y i) := P.factor_compact
  haveI : ∀ i, Nonempty (Y i) := fun i => ⟨P.e (Classical.arbitrary X) i⟩
  have hd (i : τ) : Dichotomy (Y i) True := by
    rcases h i with hf|hr|hc
    · exact hf.order
    · exact (b.round P i hr).order (b.analysis P i)
    exact hc.order (b.analysis P i)
  simpa using Dichotomy.product P (D := fun _ => True) hd

theorem SpaceList.strict (b : FactorTheory X) (k : Canonical K) (h : SpaceList X) :
    ∀ t, 0 < t → StrictlyDecreases (K t) :=
  (k.classify (b.positive h)).positive trivial
end
end PolarHeat
