/-
The derivative has the exact limiting normalization, with no interchange of derivative and limit.
-/
import FirstFoot.PivotMass

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

variable {y : ℝ}

theorem scaled_deriv (hm : 0 < d+j) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (scaledCoeff d j t) (scaledCoeff d j t y * score (d+j) y t j) y := by
  have he := ((((hasDerivAt_id' y).pow 2).const_add (j:ℝ)).mul_const t).fun_add
    (SlopeLimit.level_deriv hm ht hy hu j)
  refine ((he.exp.div_const ((2*t)^(d*j))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    rw [scaledCoeff,exp_add,exp_log (Edge.coeff_pos hm ht h0 h1 j),Pi.pow_apply]
  rw [scaledCoeff,score,exp_add,exp_log (Edge.coeff_pos hm ht hy hu j)]
  norm_num
  ring

theorem leading_deriv (d j : ℕ) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (leading d j) (leading d j y * rate d j y) y := by
  have hd := (((hasDerivAt_id' y).log hy.ne').const_mul (d:ℝ)).fun_add
    ((((hasDerivAt_id' y).const_sub 1).log (sub_pos.mpr hu).ne').const_mul (j:ℝ))
  refine (hd.exp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with u h0 h1
    rw [leading,exp_add,exp_nat_mul,exp_nat_mul,exp_log h0,exp_log (sub_pos.mpr h1)]
  rw [leading,rate,exp_add,exp_nat_mul,exp_nat_mul,exp_log hy,exp_log (sub_pos.mpr hu)]
  ring

theorem scaled_slope_limit (hm : 0 < d+j) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => deriv (scaledCoeff d j t) y) atTop
      (𝓝 (factorials d * factorials j * deriv (leading d j) y)) := by
  rw [(leading_deriv d j hy hu).deriv,← mul_assoc]
  refine ((scaled_limit_exact hm hy hu).mul (score_limit hm hy hu)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact (scaled_deriv hm ht hy hu).deriv.symm

end SliceLimit

end
end HeatKernel.FirstFoot
