/-
A slice of a bare product equivalence changes precisely one coordinate.
-/
import PolarHeat.TensorSplitting

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    {e : X ≃ (∀ i, Y i)}

open Classical

def insertAt (e : X ≃ ∀ i, Y i) (x : X) (i : ι) (y : Y i) :=
  e.symm (Function.update (e x) i y)

omit [Fintype ι] [MetricSpace X] [∀ i, MetricSpace (Y i)] in
lemma insertAt_self (x : X) (i : ι) : insertAt e x i (e x i) = x := by
  simp [insertAt]

omit [Fintype ι] [MetricSpace X] [∀ i, MetricSpace (Y i)] in
lemma insertAt_apply (x : X) (i : ι) (y : Y i) : e (insertAt e x i y) i = y := by
  simp [insertAt]

omit [MetricSpace X] in
lemma insertAt_dist (x : X) (i : ι) (a b : Y i) :
    ∑ j, dist (e (insertAt e x i a) j) (e (insertAt e x i b) j)^2 = dist a b^2 := by
  rw [sum_eq_single i]
  · rw [insertAt_apply,insertAt_apply]
  · intro j _ hj
    simp [insertAt,Function.update_of_ne hj]
  simp

end ProductMetric

end
end PolarHeat.Riemann
