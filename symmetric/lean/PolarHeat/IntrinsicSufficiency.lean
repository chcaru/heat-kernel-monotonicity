/-
The product list implies strict decrease at every positive time for the classical heat kernel.
-/
import PolarHeat.RoundOrder
import PolarHeat.IntrinsicTable
import PolarHeat.ClassicalWalk
import PolarHeat.PaperQuantifiers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem Listed.order [Nonempty X] [CompactSpace X] (h : Listed X) : Dichotomy X True := by
  obtain ⟨τ,t,Y,m,P,a⟩ := h
  haveI : ∀ i, CompactSpace (Y i) := P.factor_compact
  haveI : ∀ i, Nonempty (Y i) := fun i => ⟨P.e (Classical.arbitrary X) i⟩
  have hd (i : τ) : Dichotomy (Y i) True := by
    rcases a i with hf|hr|hc
    · exact hf.order
    · exact hr.order
    exact hc.order
  simpa using Dichotomy.product P (D := fun _ => True) hd

theorem Symmetric.sufficient (s : Symmetric E X) (k : HeatKernel E μ K) (h : Listed X) :
    Strict K ∧ ArbitrarilyLate K ∧ InfinitelyOften K := by
  haveI := s.compact
  haveI := s.connected
  have a := (s.canonical k).classify h.order
  have b := Classification.unbounded_of_all (a.positive trivial)
  exact ⟨a.positive trivial,late_iff.mpr b,infinitely_iff.mpr (fun hf => b hf.bddAbove)⟩
end
end PolarHeat.Riemann
