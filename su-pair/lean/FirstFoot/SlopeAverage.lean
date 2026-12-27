/-
The logarithmic derivative of the determinant at one is a positive average of the raw scores.
-/
import FirstFoot.SlopeAdjusted

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ}

def total (m : ℕ) (t y : ℝ) := (bank m m y 1).eval t 0

theorem total_sum (m : ℕ) (ht : 0 < t) (y : ℝ) :
    HasSum (Edge.coeff m t y) (total m t y) := by
  simpa only [mul_zero,exp_zero,one_mul,total] using Edge.coeff_spec m ht y 0

theorem total_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    0 < total m t y :=
  (Edge.coeff_pos hm ht hy hu 0).trans_le ((total_sum m ht y).summable.le_tsum 0
    (fun i _ => (Edge.coeff_pos hm ht hy hu i).le) |>.trans_eq (total_sum m ht y).tsum_eq)

theorem tangent_sum (m : ℕ) (ht : 0 < t) (y : ℝ) :
    HasSum ((coefficients m 1 m ht 0).d y) ((bank m m y 2).tangent.eval t 0) := by
  have he := Mixed.byTime_value m m 1 0 y 0 ht
  rw [Mixed.byTime_change _ _ _ _ ht,Mixed.stripped_one,zero_mul,sub_zero,mul_zero,exp_zero,
    one_mul,Wronskians.value,series_real,Complex.ofReal_re,sub_self] at he
  rw [he]
  simpa only [totalSum,stretch,mul_zero,exp_zero,one_mul] using
    (Mixed.rapid_summable ((coefficients m 1 m ht 0).bound_d.rapid y)).hasSum

theorem average (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasSum (fun j => level m t y j * Edge.coeff m t y j)
      (bulk m y t * total m t y) := by
  rw [bulk,show (bank m m y 1).eval t 0 = total m t y from rfl,
    div_mul_cancel₀ _ (total_pos hm ht hy hu).ne']
  refine (Equiv.addRight (1:ℤ)).hasSum_iff.mp ((tangent_sum m ht y).congr_fun fun j => ?_)
  have hd := (coefficients m 1 m ht 0).deriv j y
  have he : (fun z => (coefficients m 1 m ht 0).f z j) =
      fun z => Edge.coeff m t z (j+1) := by
    funext z
    exact (Edge.coeff_eq m ht z j).symm
  rw [he] at hd
  have hp := (Edge.coeff_pos hm ht hy hu (j+1)).ne'
  have hc := (level_deriv hm ht hy hu (j+1)).unique (hd.log hp)
  rw [Function.comp_apply,Equiv.coe_addRight,hc,div_mul_cancel₀ _ hp]

end SlopeLimit

end
end HeatKernel.FirstFoot
