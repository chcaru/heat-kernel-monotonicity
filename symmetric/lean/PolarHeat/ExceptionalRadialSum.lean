/-
The radial sum on the orbit of the highest root is twice the displayed sum over positive roots.
-/
import PolarHeat.ExceptionalBins
import PolarHeat.ExceptionalEdgeSum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Ray
variable {v : Ray n} (f : Frame r a w) (h : v.Valid T)

theorem signed (e : Ray n) (f : Frame r a w) (B : List (Row n)) :
    moment ((full B).map (axisVec r a)) (e.point w) (e.point w) =
      2 * (B.map fun l => e.term (e.pairing l)).sum := by
  have hn l : axisVec r a (-l) = -axisVec r a l := by
    simp [axisVec,rescale,combine_neg]
  unfold moment full term
  simp only [List.map_append,List.map_reverse,List.map_map,Function.comp_def,
    hn,inner_neg_left,root e f, mul_neg,sin_neg,neg_mul,neg_neg, List.sum_append,List.sum_reverse,
    two_mul]

theorem radial [Finite (group R)] (e : Ray n)
    (g : Diagram r a) (h : Restricted r m a R) (t : ESeries n) :
    test R (axisVec r a t.table.θ) (e.point (weights t.table a)) (e.point (weights t.table a)) =
      2 * e.total t.table := by
  classical
  have b := g.setup h t
  rw [test,g.root_set h, List.sum_toFinset _ (t.certified.orbits.roots.once.map b.base.injective),
    total_eq]
  exact signed e b.base _

end Ray

end
end PolarHeat.Exceptional
