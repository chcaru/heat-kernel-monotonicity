/-
The raw Gaussian determinant and the mixed derivative at every integer lift.
-/
import FirstFoot.IntegerArc

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

def rawZ (m : ℕ) (j : ℤ) (t y : ℝ) :=
  exp (t*(j+y:ℝ)^2/(m+1))*coeff m t y j / sin (π*y)^m

theorem rawZ_pos (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    0 < rawZ m j T D :=
  div_pos (mul_pos (exp_pos _) (coeff_pos hm ht hD.1 hD.2 _)) (pow_pos (Mixed.sine hD.1 hD.2) _)

theorem rawZ_slope (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    HasDerivAt (fun y => log (rawZ m j T y))
      (slopeZ m D j T + 2*T*((j-m*D)/(m+1))) D := by
  have hd := ((((hasDerivAt_id' D).const_add (j:ℝ)).pow 2).const_mul T).div_const (m+1:ℝ)
  have he := SlopeLimit.level_deriv hm ht hD.1 hD.2 j
  have hs := (((hasDerivAt_id' D).const_mul π).sin.log (Mixed.sine hD.1 hD.2).ne').const_mul (m:ℝ)
  refine (((hd.fun_add he).fun_sub hs).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hD.1,gt_mem_nhds hD.2] with u h0 h1
    have ha := (coeff_pos hm ht h0 h1 j).ne'
    rw [rawZ,log_div (mul_ne_zero (exp_pos _).ne' ha) (pow_ne_zero _ (Mixed.sine h0 h1).ne'),
      log_mul (exp_pos _).ne' ha,log_exp,log_pow,Pi.pow_apply]
  · unfold slopeZ SliceLimit.score
    norm_num
    field_simp
    ring

theorem rawZ_mixed (hm : 0 < m) (hD : D ∈ Ioo (0:ℝ) 1) (ht : 0 < T) (j : ℤ) :
    HasDerivAt (fun t => deriv (fun y => log (rawZ m j t y)) D)
      (2*((windingZ hm ht hD j).mean - m*(j+D)/(m+1))) T := by
  have hd := ((hasDerivAt_id' T).const_mul 2).mul_const ((j-m*D)/(m+1))
  refine (((mixedZ hm hD ht j).fun_add hd).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with u hu
    exact (rawZ_slope hm hD hu j).deriv
  rw [lossZ,dif_pos ht]
  field_simp
  ring

end SignedChange

end
end HeatKernel.FirstFoot
