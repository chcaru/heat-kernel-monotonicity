/-
All time quantifiers for a compact metric heat kernel with irreducible
polar data. The metric, eigenspace, PDE, interior, cover and local
face inputs are explicit. No assumption of the classification is made.
-/
import PolarHeat.IrreducibleTable
import PolarHeat.CoverData

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {L Q H : Submodule ℤ V} {x y z : V} {r s l : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open MeasureTheory

variable {G : ℝ → V → ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {M : LocalFlats X L} {K : ℝ → X → X → ℝ}


variable [FiniteDimensional ℝ V] [DiscreteTopology L] [CompactSpace X]

/-- The two asymptotic inputs concern disjoint cases. For a proper
extension use ordinary off-cut and semigroup estimates on the cover.
At the coroot lattice use the local weak equation at the specified
face and only ordinary interior expansions. -/
structure PolarModel (c : Cartan R) (L : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop where
  periods : CentralForm R L
  equation : PolarData L R G
  cover : L ≠ corootSpan R → CoverData R L (corootSpan R) G
  face : L = corootSpan R → ¬c.Listed L → c.Edge G

namespace PolarModel
variable {c : Cartan R} (m : PolarModel c L G) (base : SpectralSpace M μ K G)
include m base

omit [DiscreteTopology L] in
theorem strict (hl : c.Listed L) (t : ℝ) (ht : 0 < t) : StrictlyDecreases (K t) :=
  (c.positive m.periods hl).order base m.equation t ht

omit [CompactSpace X] in
theorem tests (hf : ¬Failure K) : CentralTests R L (corootSpan R) := by
  by_cases h : L = corootSpan R
  · rw [← h]
    exact CentralTests.self _ _
  exact (m.cover h).tests base hf

omit [CompactSpace X] in
theorem proper (hn : ¬c.Listed L) (hl : L ≠ corootSpan R) : Failure K :=
  by_contra fun h => hl (c.simply_connected m.periods (m.tests base h) hn)

omit [CompactSpace X] in
theorem finite (hn : ¬c.Listed L) : (timesOf K).Finite := by
  by_cases h : Failure K
  · exact h.finite
  rw [base.times]
  exact c.finite m.periods (m.tests base h) hn base.regular.1 (fun he => m.face he hn)

theorem classify : Classification K (c.Listed L) := ⟨m.strict base,m.finite base⟩

theorem equivalent :
    List.TFAE [¬BddAbove (timesOf K), (timesOf K).Infinite,
      c.Listed L, ∀ t, 0 < t → StrictlyDecreases (K t)] :=
  (m.classify base).equivalent

end PolarModel
end
end PolarHeat
