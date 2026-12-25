/-
The full denominator includes the difference of the two moving turns.
-/
import FirstFoot.RadialGaussian

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t y : ℝ}

def denominator (d : ℕ) (y h : ℝ) :=
  (sinc (π*h))^d * (sin (π*((1+h)*y)))^d * sin (π*((1+h)*y-h))

theorem denominator_zero (d : ℕ) (y : ℝ) :
    denominator d y 0 = sin (π*y)^(d+1) := by
  simp [denominator,pow_succ]

theorem sinc_rate : Rate (fun h => sinc (π*h)) 0 0 := by
  have hd : HasDerivAt sinc 0 (π*0) := by rw [mul_zero]; exact sinc_slope
  simpa only [Rate,Function.comp_def,zero_mul,mul_zero] using
    hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul π)

theorem denominator_rate (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Rate (denominator d y)
      (displacement d y * (↑(d+1:ℕ)*(cos (π*y)*π / sin (π*y)))) 0 := by
  have hn := (Mixed.sine hy hu).ne'
  have h := (hasDerivAt_id' (0:ℝ)).const_add 1 |>.mul_const y
  have ha := Rate.sin (h.const_mul π) (by simpa only [add_zero,one_mul] using hn)
  have hb := Rate.sin ((h.fun_sub (hasDerivAt_id' (0:ℝ))).const_mul π)
    (by simpa only [add_zero,one_mul,sub_zero] using hn)
  apply (((sinc_rate.pow d).mul (ha.pow d)).mul hb).congr
  simp only [mul_zero,add_zero,zero_add,sub_zero,one_mul,Nat.cast_succ,displacement]
  field_simp
  ring

end Radial

end
end HeatKernel.FirstFoot
