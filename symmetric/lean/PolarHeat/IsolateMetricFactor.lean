/-
Isolate one factor of a finite product and retain the Euclidean metric on the remaining product.
-/
import PolarHeat.EuclideanProduct
import PolarHeat.MetricRectangle

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (P : MetricProduct X Y)

open Classical

def rest (i : ι) (Y : ι → Type) [∀ j, MetricSpace (Y j)] :=
  PiLp 2 (fun j : {j // j ≠ i} => Y j)

instance restMetric (i : ι) : MetricSpace (rest i Y) := by
  unfold rest
  infer_instance

def isolate (i : ι) : Rectangle X (Y i) (rest i Y) where
  e := (P.e.trans (Equiv.piSplitAt i Y)).trans (Equiv.prodCongr (Equiv.refl _) <|
    (PiLp.homeomorph 2 (fun j : {j // j ≠ i} => Y j)).toEquiv.symm)
  square := by
    intro x y
    let f := fun j => dist (P.e x j) (P.e y j)^2
    have h : ∑ j, f j = f i + ∑ j : {j // j ≠ i}, f j := by
      rw [← Finset.add_sum_erase _ f (mem_univ i),
        Finset.sum_subtype (p:=fun j => j ≠ i) _ (by simp) f]
    rw [P.pythagoras]
    refine h.trans ?_
    congr 1
    exact (MetricProduct.square
      ((PiLp.homeomorph 2 (fun j : {j // j ≠ i} => Y j)).symm (fun j => P.e x j))
      ((PiLp.homeomorph 2 (fun j : {j // j ≠ i} => Y j)).symm (fun j => P.e y j))).symm

end ProductMetric

end
end PolarHeat.Riemann
