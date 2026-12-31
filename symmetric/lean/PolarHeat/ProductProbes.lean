/-
The centered observations of one factor are centered observations on the whole space.
-/
import PolarHeat.OneFactor
import PolarHeat.ProductVolume

open Filter Finset
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (P : MetricProduct X Y)

theorem slice_point (x : X) (i : ι) : P.slice x i (P.e x i) = x := by
  apply P.e.injective
  ext j
  by_cases h : j = i
  · subst j
    exact P.coordinate _ _ _
  exact P.unchanged x _ h

theorem slice_at (x : X) (i : ι) : Tendsto (P.slice x i) (𝓝 (P.e x i)) (𝓝 x) := by
  have h : Isometry (P.slice x i) := Isometry.of_dist_eq (P.slice_dist x i)
  simpa only [slice_point] using h.continuous.tendsto (P.e x i)

theorem probe (x z : X) (i : ι) (y : Y i) :
    dist (P.e z i) y ^ 2 / 2 - dist (P.e z i) (P.e x i) ^ 2 / 2 =
      dist z (P.slice x i y) ^ 2 / 2 - dist z x ^ 2 / 2 := by
  rw [P.pythagoras,P.pythagoras,← sub_div,← sub_div,← sum_sub_distrib,sum_eq_single i]
  · rw [P.coordinate]
  · intro j _ h
    rw [P.unchanged x y h,sub_self]
  simp
end ProductMetric

end
end PolarHeat.Riemann
