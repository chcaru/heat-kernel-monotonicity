/-
The first two spatial derivatives in fixed-period coordinates.
-/
import FirstFoot.ParaGauge

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} {t : ℝ}

def drift (f : Heat n) (t v : ℝ) :=
  f.slope t (t*v) - (n*v/2)*f.eval t (t*v)

theorem weight_deriv (n K t v : ℝ) :
    HasDerivAt (fun w => exp (t*rate n K w))
      (-(t*(n*v/2))*exp (t*rate n K v)) v := by
  refine ((((((hasDerivAt_id' v).fun_pow 2).const_mul n).div_const 4).const_sub K).const_mul t).exp.congr_deriv ?_
  norm_num [rate]
  ring

theorem space_deriv (f : Heat n) (ht : 0 < t) (K v : ℝ) :
    HasDerivAt (gauge f K t) (t * exp (t*rate n K v) * drift f t v) v := by
  have hd := (f.derivative ht (t*v)).comp v ((hasDerivAt_id' v).const_mul t)
  refine ((weight_deriv n K t v).fun_mul hd).congr_deriv ?_
  simp only [Function.comp_apply,drift]
  ring

theorem drift_deriv (f : Heat n) (ht : 0 < t) (v : ℝ) :
    HasDerivAt (drift f t) (t*((f.wr.P t (t*v)).c - (n*v/2)*f.slope t (t*v))
      - n/2*f.eval t (t*v)) v := by
  have hl := (hasDerivAt_id' v).const_mul t
  have hd := (f.derivative ht (t*v)).comp v hl
  have hh : HasDerivAt (fun w => f.slope t (t*w)) ((f.wr.P t (t*v)).c * (t*1)) v :=
    ((f.wr.horizontal t ht).b (t*v)).comp v hl
  refine (hh.fun_sub ((((hasDerivAt_id' v).const_mul (n:ℝ)).div_const 2).fun_mul hd)).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

theorem time_deriv (f : Heat n) (ht : 0 < t) (K v : ℝ) :
    HasDerivAt (fun r => gauge f K r v) (exp (t*rate n K v) *
      (rate n K v * f.eval t (t*v) + (f.wr.K t (t*v)).a + v*f.slope t (t*v))) t := by
  have hd := (f.wr.chain ht ((hasDerivAt_id' t).mul_const v)).a
  refine ((((hasDerivAt_id' t).mul_const (rate n K v)).exp).fun_mul hd).congr_deriv ?_
  change _ * (1 * _) * f.eval t (t*v) + _ * ((f.wr.K t (t*v)).a + 1*v * f.slope t (t*v)) = _
  ring

end Parabolic

end
end HeatKernel.FirstFoot
