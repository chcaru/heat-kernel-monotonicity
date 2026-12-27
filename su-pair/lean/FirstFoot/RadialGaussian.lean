/-
The scalar from removing the mean coordinate combines with the extra collision derivative.
-/
import FirstFoot.RadialRate

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {t y : ℝ}

def adjust (d : ℕ) (t y h : ℝ) :=
  exp (t*((1+h)*(1+y))^2/(↑(d+1:ℕ)+1))

def weighted (d : ℕ) (ht : 0 < t) (y h : ℝ) :=
  adjust d t y h * joined d ht y h

def displacement (d : ℕ) (y : ℝ) := y - 1/(d+1)

theorem adjust_rate (d : ℕ) (t y : ℝ) :
    Rate (adjust d t y) (2*t*(1+y)^2/(↑(d+1:ℕ)+1)) 0 := by
  apply Rate.exp
  have h := (((hasDerivAt_id' (0:ℝ)).const_add 1).mul_const (1+y)).pow 2
  apply ((h.const_mul t).div_const ((↑(d+1:ℕ):ℝ)+1)).congr_deriv
  norm_num
  ring

theorem joined_rate (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Rate (joined d ht y)
      (displacement d y * Mixed.score (d+1) y t - 2*t*(1+y)/(d+1)) 0 := by
  have hn := (Edge.coeff_pos (Nat.succ_pos d) ht hy hu 1).ne'
  have he := ((restored_deriv d ht y).log hn).deriv
  apply (joined_deriv d ht y).congr_deriv
  rw [joined_zero,displacement,Mixed.score,he]
  field_simp

theorem weighted_rate (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Rate (weighted d ht y)
      (displacement d y * (2*t*(1+y)/(↑(d+1:ℕ)+1) + Mixed.score (d+1) y t)) 0 := by
  apply ((adjust_rate d t y).mul (joined_rate d ht hy hu)).congr
  rw [displacement,Nat.cast_succ]
  field_simp
  ring

end Radial

end
end HeatKernel.FirstFoot
