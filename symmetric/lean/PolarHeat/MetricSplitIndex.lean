/-
Two distinct nontrivial factors yield a binary nontrivial product.
-/
import PolarHeat.IsolateMetricFactor

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (P : MetricProduct X Y)

include P in
theorem split_of_two (x : X) {i j : ι} (hij : i ≠ j) (hi : Nontrivial (Y i))
    (hj : Nontrivial (Y j)) : Riemann.Splits X := by
  classical
  let Z := fun k : {k // k ≠ i} => Y k
  let v : ∀ k, Z k := fun k => P.e x k
  let a : {k // k ≠ i} := ⟨j,hij.symm⟩
  obtain ⟨u,hu⟩ := exists_ne (P.e x j)
  have h : Nontrivial (∀ k, Z k) := by
    refine ⟨Function.update v a u,v,fun e => hu ?_⟩
    exact (Function.update_self a u v).symm.trans (congrFun e a)
  let p := isolate P i
  exact ⟨_,_,_,_,hi,(PiLp.homeomorph 2 Z).toEquiv.nontrivial,p.e,p.square⟩

end ProductMetric

end
end PolarHeat.Riemann
