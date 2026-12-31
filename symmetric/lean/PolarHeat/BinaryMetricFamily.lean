/-
Encode a nontrivial rectangle as a finite product of two nontrivial metric factors.
-/
import PolarHeat.MetricSplitIndex

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]

theorem binary (h : Riemann.Splits X) :
    ∃ (Y : Fin 2 → Type) (_ : ∀ i, MetricSpace (Y i)) (_ : MetricProduct X Y),
      ∀ i, Nontrivial (Y i) := by
  obtain ⟨A,B,a,b,ha,hb,e,h⟩ := h
  let Y : Fin 2 → Type := ![A,B]
  letI : ∀ i, MetricSpace (Y i) := Fin.cases a (Fin.cases b (fun i => Fin.elim0 i))
  let f : X ≃ ∀ i, Y i := e.trans (piFinTwoEquiv Y).symm
  refine ⟨Y,inferInstance,⟨f,?_⟩,?_⟩
  · intro x y
    rw [Fin.sum_univ_two]
    exact h x y
  intro i
  fin_cases i
  · exact ha
  exact hb

end ProductMetric

end
end PolarHeat.Riemann
