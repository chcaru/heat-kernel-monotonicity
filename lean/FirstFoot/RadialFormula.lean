/-
The two interior values use the ordinary sine denominator with no removable singularities.
-/
import FirstFoot.RadialSurface

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {d : ℕ} {t y s : ℝ} {a : Coeff}

def sineProduct (d : ℕ) (y s : ℝ) :=
  sin (π*(s-1))^d * sin (π*(s*y))^d * sin (π*(s*y-(s-1)))

theorem sineProduct_ne (d : ℕ) (hy : 0 < y) (hu : y < 1) (hs : 0 < s) (hl : s < 1) :
    sineProduct d y s ≠ 0 := by
  have hv := Mixed.sine (sub_pos.mpr hl) (sub_lt_self (1:ℝ) hs)
  have ha := Mixed.sine (mul_pos hs hy) ((mul_lt_of_lt_one_right hs hu).trans hl)
  have hb := Mixed.sine (sub_pos.mpr ((sub_neg.mpr hl).trans (mul_pos hs hy)))
    (by linarith only [mul_lt_of_lt_one_right hs hu] : s*y-(s-1) < 1)
  rw [sineProduct,← neg_sub 1 s,mul_neg,sin_neg,neg_sub]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hv.ne')) (pow_ne_zero _ ha.ne'))
    hb.ne'

def offWall (d : ℕ) (t y s : ℝ) (a : Coeff) :=
  d.factorial * π^d * exp (t*(s*(1+y))^2/(↑(d+1:ℕ)+1)) * a 1 / sineProduct d y s

theorem formula (ht : 0 < t) (hs : s ≠ 1) (ha : Represents d t y s a) :
    onRay d ht y s = offWall d t y s a := by
  rw [ha.unique (represents d ht y s)]
  have hn := sub_ne_zero.mpr hs
  rw [onRay,displaced,weighted,adjust,joined,remove,if_neg hn,denominator,
    sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hn),div_pow,mul_pow π (s-1),add_sub_cancel,
    offWall,sineProduct,windingCoeffs,selected]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  have hh := pow_ne_zero d hn
  field_simp

end Radial

end
end HeatKernel.FirstFoot
