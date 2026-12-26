/-
The logarithmic correction in the tilt balances the two families of derivative rows.
-/
import FirstFoot.SliceApprox

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

def tilt (d j : ℕ) (s t : ℝ) :=
  1 + (s + j*log (2*t) - d*log (2*t))/t

theorem reciprocal : Tendsto (fun t : ℝ => 1/(2*t)) atTop (𝓝 0) := by
  simpa only [one_div,Function.comp_def,id_eq] using tendsto_inv_atTop_zero.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))

theorem sublinear : Tendsto (fun t : ℝ => log (2*t)/t) atTop (𝓝 0) := by
  have ha := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hb := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ha).const_mul 2
  rw [mul_zero] at hb
  apply hb.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,id_eq,pow_one,exp_neg,exp_log (by positivity : 0 < 2*t)]
  field_simp

theorem tilt_limit (d j : ℕ) (s : ℝ) : Tendsto (tilt d j s) atTop (𝓝 1) := by
  have h := (((tendsto_const_nhds (x := s)).div_atTop tendsto_id).add
    (sublinear.const_mul (j:ℝ))).sub (sublinear.const_mul (d:ℝ))
  unfold tilt
  simpa only [id_eq,sub_div,add_div,mul_div_assoc,mul_zero,add_zero,sub_zero] using h.const_add 1

theorem tilt_weight (σ d j : ℕ) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    weight σ (tilt d j s) t = (exp s * wave σ 1)*(2*t)^j/(2*t)^d := by
  rw [weight,tilt,
    show -t*(1-(1+(s+j*log (2*t)-d*log (2*t))/t)) =
      s+j*log (2*t)-d*log (2*t) by field_simp; ring,
    exp_sub,exp_add,exp_nat_mul,exp_nat_mul,exp_log (by positivity)]
  ring

end SliceLimit

end
end HeatKernel.FirstFoot
