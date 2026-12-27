/-
The leading radial curvature with time in the Gaussian parameter.
For physical time, multiply this constant by pi to the fourth.
-/
import FootCurvature.Numerator

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {t y : ℝ}

def base (d : ℕ) (y : ℝ) :=
  2 * (4 + (d+2)*y*(4*y) + ((d+1)*(d+2)/2)*y^2*(4*y^2)) /
    ((d+1)*(d+2))

theorem second_limit (hd : 0 < d) (hy : 0 < y) (hu : y < 1) :
    Tendsto (fun t => (t⁻¹)^2 * normalizedSecond d y t) atTop (𝓝 (base d y)) := by
  have h0 := ratio_limit 0 hd hy hu (show 2 ≤ 2 from le_rfl)
  have h1 := ratio_limit 1 hd hy hu (show 1 ≤ 2 by decide)
  have h2 := ratio_limit 2 hd hy hu (show 0 ≤ 2 by decide)
  have hh := (((h0.add (h1.const_mul ((d+2)*y))).add
    (h2.const_mul (((d+1)*(d+2)/2)*y^2))).const_mul 2).div_const ((d+1)*(d+2))
  convert hh using 2
  · norm_num [normalizedSecond,secondEntry,ratio]
    ring
  unfold base
  ring

def curvature (d : ℕ) := 4*(d:ℝ) / (((d:ℝ)+1)^2*(d+2))

theorem curvature_pos (hd : 0 < d) : 0 < curvature d := by unfold curvature; positivity

theorem base_eq (d : ℕ) (hp : displacement d y = 0) :
    base d y - coefficient d y ^ 2 = curvature d := by
  rw [show y = 1/((d:ℝ)+1) from sub_eq_zero.mp hp,base,coefficient,curvature]
  field_simp
  ring

theorem rate_limit (hd : 0 < d) (hy : 0 < y) (hu : y < 1) (hp : displacement d y = 0) :
    Tendsto (fun t => (t⁻¹)^2 * rate d y t) atTop (𝓝 (curvature d)) := by
  have hh := ((second_limit hd hy hu).add (tendsto_inv_atTop_zero.mul_const
    (coefficient d y))).sub_const (coefficient d y ^ 2)
  rw [zero_mul,add_zero,base_eq d hp] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [rate]
  field_simp

end
end HeatKernel.FirstFoot.FootCurvature
