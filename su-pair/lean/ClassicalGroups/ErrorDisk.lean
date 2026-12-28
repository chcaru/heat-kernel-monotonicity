/-
Differentiable corrections on the disk and their uniform bounds.
-/
import ClassicalGroups.ProfileFormula

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def big := 128*L*36+288

theorem big_pos : 0 < big := by have := L_pos;unfold big;positivity

theorem bound_drift {s : ℂ} (hz : 0 ≤ z) (hs : ‖s‖ < 1/32) :
    ‖drift z s‖ ≤ z := by
  rw [drift,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz]
  apply mul_le_of_le_one_right hz
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  nlinarith [norm_nonneg s]

theorem small_bound (w : Domain m T z) :
    AnalyticBound (small m T z) 0 (1/32) (big*delta m z) := by
  have he := offset_bound w
  constructor
  · refine (he.1.sub (differentiableOn_const _)).sub ?_
    unfold drift;fun_prop
  intro s hs
  have hn : ‖s‖ < 1/32 := by simpa using hs
  have hm := w.rank
  have hz : 0 < z := by linarith [w.left]
  have ht : z/((m:ℝ)+1) ≤ 12*(1/m) := by field_simp;nlinarith [w.right]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (he.2 s hs)
      (he.2 0 (Metric.mem_ball_self (by norm_num)))))
    ((bound_drift (by positivity : 0 ≤ z/((m:ℝ)+1)) hn).trans ht) |>.trans ?_)
  rw [big]
  linarith only [mul_le_mul_of_nonneg_left (err_delta w.toScale) L_pos.le,delta_lower w.toScale]

def logLinear (a : ℝ) (s : ℂ) := Complex.log (1+(a:ℂ)*s)

theorem logLinear_bound (h : |x| ≤ 12) : AnalyticBound (logLinear x) 0 (1/32) 1 := by
  have hh (s : ℂ) (hs : s ∈ Metric.ball (0:ℂ) (1/32)) : ‖(x:ℂ)*s‖ ≤ 1/2 := by
    have hn : ‖s‖ < 1/32 := by simpa using hs
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [norm_nonneg s]
  constructor
  · exact (DifferentiableOn.clog (f:=fun s => 1+(x:ℂ)*s) (by fun_prop) fun s hs =>
      Complex.mem_slitPlane_of_norm_lt_one (by linarith [hh s hs]))
  intro s hs
  have hx := hh s hs
  refine (Complex.norm_log_one_add_le (show ‖(x:ℂ)*s‖ < 1 by linarith)).trans ?_
  have hv : (1-‖(x:ℂ)*s‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)];linarith
  nlinarith [norm_nonneg ((x:ℂ)*s),mul_le_mul_of_nonneg_left hv (sq_nonneg ‖(x:ℂ)*s‖)]

theorem correction_bound (w : Scale m T z) :
    AnalyticBound (correction z) 0 (1/32) 14 := by
  have hx := logLinear_bound (x:=-slow z) (by
    rw [abs_neg,abs_of_pos (slow_bounds w).1];linarith [(slow_bounds w).2])
  have hy := logLinear_bound (x:=rate z) (by rw [abs_of_pos w.rate_bounds.1];exact w.rate_bounds.2)
  constructor
  · exact (DifferentiableOn.add (f:=drift z) (by unfold drift;fun_prop) hx.1).sub hy.1
  intro s hs
  have hv := bound_drift (by linarith [w.left] : 0 ≤ z) (s:=s) (by simpa using hs)
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hv.trans w.right) (hx.2 s hs))) (hy.2 s hs)).trans (by norm_num))
end
end HeatKernel.FirstFoot.Layer
