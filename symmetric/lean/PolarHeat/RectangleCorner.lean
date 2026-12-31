/-
A corner saturates the Pythagorean upper bound only at the opposite product point.
-/
import PolarHeat.MetricRectangle

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

theorem opposite {o : X} (hx : (p.e x).2 = (p.e o).2) (hy : (p.e y).1 = (p.e o).1)
    (ha : dist x z = dist o y) (hb : dist y z = dist o x)
    (he : dist o z^2 = dist o x^2 + dist o y^2) :
    p.e z = ((p.e x).1,(p.e y).2) := by
  have h := p.square x z
  have k := p.square y z
  rw [ha,hx] at h
  rw [hb,hy] at k
  rw [p.square o z] at he
  apply Prod.ext
  · apply dist_eq_zero.mp
    change dist (p.e z).1 (p.e x).1 = 0
    rw [dist_comm]
    nlinarith [sq_nonneg (dist (p.e y).2 (p.e z).2)]
  · apply dist_eq_zero.mp
    change dist (p.e z).2 (p.e y).2 = 0
    rw [dist_comm]
    nlinarith [sq_nonneg (dist (p.e x).1 (p.e z).1)]
end Rectangle
end
end PolarHeat
