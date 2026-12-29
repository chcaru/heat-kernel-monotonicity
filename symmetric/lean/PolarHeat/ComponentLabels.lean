/-
Recognize the factors after the forced period split using the de Rham cover and the one-point labels.
-/
import PolarHeat.SingleBlock
import PolarHeat.RoundQuotient
import PolarHeat.FlatSlice

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


open Deck.Presentation

variable {U : Type} [MetricSpace U] {Y : Piece R L → Type} [∀ i, MetricSpace (Y i)]
    {p : Presentation X U R L Y} [FiniteDimensional ℝ V]

structure ComponentLabels (p : Presentation X U R L Y) : Prop where
  flat : ∀ s : Piece R L, s.val = (curved R)ᗮ → Nonempty (p.FlatLabel s)
  antipodes : ∀ (s : Piece R L) i j, Lock R L i j → s.val = block R i ⊔ block R j →
    Nonempty (p.RoundLabel s i j)
  block_chart : ∀ (s : Piece R L) i, s.val = block R i →
    ∃ (g : MetricRoots (p.Component s) (rootsIn R s.val) (periodsIn L s.val))
      (c : Cartan (rootsIn R s.val)), BlockTheory g c

variable [CompactSpace X] [DiscreteTopology L]

theorem ComponentLabels.admissible (l : ComponentLabels p) (h : CentralForm R L)
    (d : Decomposition R L) (a : FactorTheory X) (s : Piece R L) :
    Admissibility (p.Component s) := by
  haveI := p.compact d s
  have f : StandardAnalysis (p.Component s) := a.analysis (p.product d) s
  rcases d.factors s.val s.property with he | ⟨i,hi⟩ | ⟨i,j,hij,e,w⟩
  · obtain ⟨q⟩ := l.flat s he
    exact ⟨_,q.classify d,fun u => Or.inl u⟩
  · obtain ⟨g,c,b⟩ := l.block_chart s i hi
    exact b.admissible (central_restrict h s.val) f
  obtain ⟨q⟩ := l.antipodes s i j hij e
  have hr := q.joint hij h.periods w d
  exact ⟨True,(a.round (p.product d) s hr).order f,fun _ => Or.inr (Or.inl hr)⟩
end
end PolarHeat
