/-
Explicit control of the entropy exponent by the endpoints of the thick-column interval.
-/
import ClassicalGroups.BinomialNeighbors

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


theorem entropy_log (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    -x+x^2/2 ≤ (1-x)*log (1-x) := by
  let f := fun y : ℝ => (1-y)*log (1-y)+y-y^2/2
  have hd (y : ℝ) (h : y < 1) : HasDerivAt f (-log (1-y)-y) y := by
    have hu : 0 < 1-y := by linarith
    have hy := hasDerivAt_id' y
    have hh := hy.const_sub 1
    exact (((hh.fun_mul (hh.log hu.ne')).fun_add hy).fun_sub ((hy.pow 2).div_const 2)).congr_deriv
      (by norm_num;field_simp;ring)
  have he : MonotoneOn f (Set.Iio 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => -log (1-y)-y) (convex_Iio _)
      (fun y h => (hd y h).continuousAt.continuousWithinAt)
      (fun y h => (hd y (Set.mem_Iio.mp (interior_subset h))).hasDerivWithinAt)
    intro y h
    linarith [log_le_sub_one_of_pos (sub_pos.mpr (Set.mem_Iio.mp (interior_subset h)))]
  have h := he (show (0:ℝ) ∈ Set.Iio 1 by simp) hx.2 hx.1.le
  norm_num [f] at h
  linarith

def excessRate (b x : ℝ) := 3-2*log x-b+(b-1)*x

theorem tangent_log {y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y ≤ log x+(y-x)/x := by
  have hh := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at hh
  rw [sub_div,div_self hx.ne']
  linarith

theorem endpoint_low (hb : 8.38 ≤ b) : excessRate b (1/b) ≤ -0.20 := by
  have hp : 0 < b := by linarith
  have h : log 8.38 ≤ 2.13 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2.13 by norm_num) 10
    norm_num [sum_range_succ,Nat.factorial] at this
    linarith
  have he := tangent_log (by norm_num : (0:ℝ) < 8.38) hp
  norm_num at he
  rw [excessRate,one_div,log_inv,sub_mul,mul_inv_cancel₀ hp.ne',one_mul]
  rcases le_total b 10 with hh|hh
  · linarith [one_div_le_one_div_of_le hp hh,show 1/b = b⁻¹ by ring]
  linarith [inv_pos.mpr hp]

theorem endpoint_high (hb : 8.38 ≤ b) : excessRate b (1/2) ≤ -0.2 := by
  rw [excessRate,one_div,log_inv]
  linarith [log_two_lt_d9]

theorem excess_rate (hb : 8.38 ≤ b) (hx : x ∈ Set.Icc (1/b) (1/2)) :
    excessRate b x ≤ -0.2 := by
  have hp : 0 < b := by linarith
  have h : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have he {y : ℝ} (hy : 0 < y) :
      excessRate b x + (b-1-2/x)*(y-x) ≤ excessRate b y := by
    have hh := tangent_log h hy
    unfold excessRate
    rw [sub_mul (b-1) (2/x),show 2/x*(y-x)=2*((y-x)/x) by ring]
    linarith
  rcases le_total (b-1-2/x) 0 with hh|hh
  · linarith only [he (show 0 < 1/b by positivity),endpoint_low hb,
      mul_nonneg_of_nonpos_of_nonpos hh (sub_nonpos.mpr hx.1)]
  linarith only [he (show (0:ℝ) < 1/2 by norm_num),endpoint_high hb,mul_nonneg hh (sub_nonneg.mpr hx.2)]
end
end HeatKernel.FirstFoot.LateTime
