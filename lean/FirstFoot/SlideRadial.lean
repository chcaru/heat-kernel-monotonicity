/-
The positive-real generating function detects the integer shift of the entire law.
-/
import FirstFoot.TiltRebase
import FirstFoot.SampleCompare

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount Sampling

variable {n : ℕ} {X : ℤ → ℝ} {T : ℝ}

theorem radial_slide (hr : OrderedLift n T X) (ht : 0 < T) (p : ℕ) (c x : ℝ) :
    radial ((hr.slide p).summable_odds ht) c x =
      exp (-(p:ℝ)*(x-c))*radial (hr.summable_odds ht) c x := by
  let a : Tails X := hr.summable_odds ht
  let b : Tails (slide p X) := (hr.slide p).summable_odds ht
  have hm (y : ℝ) : (b.law y).mean = (a.law y).mean - p := by
    have he := hr.slide_mean ht p y
    unfold OrderedLift.tilt at he
    rw [mean_shift,mean_shift] at he
    change ((hr.slide p).bits ht y).mean = (hr.bits ht y).mean - p
    linarith only [he]
  have hd (y : ℝ) : HasDerivAt
      (fun z => log (radial b c z) - log (radial a c z) + z*p) 0 y := by
    have hh := ((log_deriv b c y).fun_sub (log_deriv a c y)).fun_add
      ((hasDerivAt_id' y).mul_const (p:ℝ))
    exact hh.congr_deriv (by rw [hm]; ring)
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x c
  simp only [radial_self,log_one,sub_self,zero_add] at he
  apply (Real.log_injOn_pos (radial_pos _ _ _) (mul_pos (exp_pos _) (radial_pos _ _ _)))
  rw [log_mul (exp_pos _).ne' (radial_pos _ _ _).ne',log_exp]
  linarith only [he]

end Sampling

end
end HeatKernel.FirstFoot
