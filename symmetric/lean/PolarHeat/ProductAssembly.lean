/-
The assembly map is continuous for any finite product with the sum-of-squares distance.
-/
import PolarHeat.ProductProbes

open Filter Finset
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {X : Type} [MetricSpace X] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (P : MetricProduct X Y)

theorem unpack : Continuous P.e.symm := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : Continuous (fun y : ∀ i, Y i => Real.sqrt (∑ i, dist (y i) (x i) ^ 2)) := by
    fun_prop
  have e : (fun y => dist (P.e.symm y) (P.e.symm x)) =
      (fun y => Real.sqrt (∑ i, dist (y i) (x i) ^ 2)) := by
    funext y
    rw [← Real.sqrt_sq dist_nonneg,P.pythagoras,P.e.apply_symm_apply,P.e.apply_symm_apply]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero,e]
  simpa using h.tendsto x
end ProductMetric

end
end PolarHeat.Riemann
