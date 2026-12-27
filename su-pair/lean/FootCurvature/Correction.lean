/-
The acceleration from removing the mean angle. Its first-order
term cancels the splitting determinant's linear term at the foot.
-/
import FootCurvature.Remove

open Finset Filter Real
open scoped Topology

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open IntegerLaw Laurent Gaussian Wronskians Contour Sampling Terminal

open Radial

variable {d : ℕ} {t y : ℝ}

def coefficient (d : ℕ) (y : ℝ) := 2*(1+y)^2/((d:ℝ)+2)

theorem adjust_first (d : ℕ) (t y x : ℝ) :
    HasDerivAt (adjust d t y) (adjust d t y x * (t*coefficient d y*(1+x))) x := by
  have h := ((((hasDerivAt_id' x).const_add 1).mul_const (1+y)).pow 2).const_mul t
  apply ((h.div_const ((↑(d+1:ℕ):ℝ)+1)).exp).congr_deriv
  simp only [adjust,coefficient,Nat.cast_succ,Pi.pow_apply,Nat.reduceSub,pow_one]
  ring

theorem adjust_expansion (d : ℕ) (t y : ℝ) :
    Quadratic (adjust d t y) (adjust d t y 0 * (t*coefficient d y))
      (adjust d t y 0 * ((t*coefficient d y)^2 + t*coefficient d y)) := by
  have hv := ((hasDerivAt_id' (0:ℝ)).const_add 1).const_mul (t*coefficient d y)
  have hh := Quadratic.of_deriv (adjust_first d t y) ((adjust_first d t y 0).fun_mul hv)
  simp only [add_zero,mul_one] at hh
  convert hh using 1
  ring

theorem lead_slope (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hp : displacement d y = 0) :
    HasDerivAt (joined d ht y) (joined d ht y 0 * (-(t*coefficient d y))) 0 := by
  have h := joined_rate d ht hy hu
  apply HasDerivAt.congr_deriv h
  simp only [hp,zero_mul,zero_sub,coefficient]
  have hy' : y = 1/((d:ℝ)+1) := sub_eq_zero.mp hp
  rw [hy']
  field_simp
  ring

end
end HeatKernel.FirstFoot.FootCurvature
