/-
In a metric rectangle, a horizontal geodesic continues horizontally through a midpoint.
-/
import PolarHeat.MetricRectangle

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

theorem beyond (h : (p.e y).2 = (p.e x).2) (ha : dist x y = dist y z)
    (hb : dist x z = 2 * dist x y) : (p.e z).2 = (p.e x).2 := by
  by_cases hu : x = y
  · rw [hu,dist_self] at hb
    rw [hu,dist_eq_zero.mp (by simpa using hb : dist y z = 0)]
  have he := p.square x z
  have hf := p.square y z
  rw [h,← ha] at hf
  rw [hb] at he
  have ht := dist_triangle (p.e x).1 (p.e y).1 (p.e z).1
  rw [(p.horizontal x y).mp h] at ht
  have hg := pow_le_pow_left₀ dist_nonneg ht 2
  have hl : dist x y ≤ dist (p.e y).1 (p.e z).1 := by
    apply le_of_mul_le_mul_left _ (dist_pos.mpr hu)
    nlinarith only [he,hf,hg]
  rw [← h]
  apply (p.horizontal y z).mpr
  exact le_antisymm (p.fst_le _ _) (ha ▸ hl)
end Rectangle
end
end PolarHeat
