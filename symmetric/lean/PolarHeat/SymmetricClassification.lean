/-
The global implication chain, with the geometric and heat-analysis input kept explicit.
-/
import PolarHeat.SplitNecessity

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


variable [FiniteDimensional ℝ V] [CompactSpace X]

def MetricProduct.unit (X : Type) [MetricSpace X] : MetricProduct X (fun _ : Unit => X) :=
  ⟨(Equiv.funUnique Unit X).symm,by intro x y;rw [Fintype.sum_unique];rfl⟩

/-- Geometric and analytic input on the space and its factors. The
de Rham data refer to the upstairs product and to the labels of
the individual slices, not to a downstairs isometry to a product. -/
structure Background (g : MetricRoots X R L) : Prop where
  periods : CentralForm R L
  analysis : FactorTheory X
  upstairs : L ≠ compactPeriods R L → Upstairs g.T R (compactPeriods R L)
  geometry : Decomposition R L → DeRhamData X R L

namespace Background
variable {g : MetricRoots X R L} (h : Background g)
include h

omit [CompactSpace X] in
lemma law : PolarAnalysis g :=
  h.analysis.analysis (MetricProduct.unit X) () g h.periods

theorem necessary (k : Canonical K) (hi : (timesOf K).Infinite) : SpaceList X := by
  haveI : Nonempty X := ⟨g.T.pole⟩
  haveI := g.discrete
  have d := h.law.split (periods_compact h.periods) h.upstairs k hi
  exact (h.geometry d).necessary h.analysis h.periods d k hi

theorem classification (k : Canonical K) : Classification K (SpaceList X) := by
  haveI : Nonempty X := ⟨g.T.pole⟩
  exact ⟨fun e => e.strict h.analysis k,fun hn => by_contra fun e => hn (h.necessary k e)⟩

theorem equivalent (k : Canonical K) :
    List.TFAE [¬BddAbove (timesOf K), (timesOf K).Infinite, SpaceList X,
      ∀ t, 0 < t → StrictlyDecreases (K t)] :=
  (h.classification k).equivalent

theorem existence : Dichotomy X (SpaceList X) := by
  obtain ⟨m,b,μ,i,K,⟨p⟩,-⟩ := h.law
  have k := p.canonical g.T.S g.M.joining
  exact ⟨K,k,h.classification k⟩

end Background
end
end PolarHeat
