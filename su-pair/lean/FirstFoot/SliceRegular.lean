/-
Time continuity of the corrected coefficients, and the slope at the zero endpoint.
-/
import FirstFoot.SliceRatio
import FirstFoot.RotorRatio
import FirstFoot.SharpRange

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m j : ℕ} {y t : ℝ}

theorem continuous_coeff (m : ℕ) (j : ℤ) (ht : 0 < t) (y : ℝ) :
    ContinuousAt (fun s => Edge.coeff m s y j) t := by
  have hh := (Mixed.rate_entry (Mixed.byTime m m 0 0 y) ht (j-1)).continuousAt
  apply hh.congr
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [Mixed.atTime,Mixed.byTime_base m m 0 y hs]
  exact ((Edge.coeff_eq m hs y (j-1)).symm.trans (by rw [sub_add_cancel]))

theorem continuous_value (m j : ℕ) (ht : 0 < t) (y : ℝ) :
    ContinuousAt (fun s => Mixed.indexedCorrected m j s y) t := by
  have ha : ContinuousAt (fun u : ℝ => exp (u*m/(m+1)*(y-j/(m:ℝ))^2)) t := by fun_prop
  have hb : ContinuousAt (fun u : ℝ => exp (u*(j+y:ℝ)^2/(m+1))) t := by fun_prop
  exact ha.mul ((hb.mul (continuous_coeff m j ht y)).div_const _)

theorem start_slope (hj : 0 < j) (hm : 0 < m) (hy : 0 < y) (hu : y < 1) :
    Tendsto (Mixed.indexedSlope m j y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  cases j with
  | zero => omega
  | succ p => exact SlopeLimit.indexed_zero p hm hy hu

end SliceLimit

end
end HeatKernel.FirstFoot
