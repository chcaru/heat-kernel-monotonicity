/-
The analytic error series of the true edge kernel relative to the geometric model.
-/
import ClassicalGroups.RealProfile

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def rescaled (m : ℕ) (T D : ℝ) :=
  EdgeJets.profile m T D / (prefactor m T*ell m T)

def leading (z D : ℝ) := (1+rate z*D)⁻¹-sigma z

theorem rescaled_sum (w : Scale m T z) (hd : |D| < 1/6) :
    HasSum (fun k => amp m T k / ell m T * D^k) (rescaled m T D) := by
  have hp := prefactor_pos m w.pos
  refine ((profile_sum w hd).div_const (prefactor m T*ell m T)).congr_fun ?_
  intro k
  have := ell_pos w
  field_simp

theorem leading_sum (w : Scale m T z) (hd : |D| < 1/32) :
    HasSum (fun k => target z k * D^k) (leading z D) := by
  have hh : |-rate z*D| < 1 := by
    rw [abs_mul,abs_neg,abs_of_pos w.rate_bounds.1]
    nlinarith [w.rate_bounds.1,w.rate_bounds.2]
  have he := (hasSum_geometric_of_abs_lt_one hh).sub (hasSum_ite_eq (0:ℕ) (sigma z))
  rw [neg_mul,sub_neg_eq_add] at he
  refine he.congr_fun ?_
  intro k
  by_cases h : k = 0
  · simp [target,h,rho]
  simp [target,h,← mul_pow]

def residual (m : ℕ) (T z : ℝ) (s : ℂ) :=
  ∑' k, (deviation m T z k:ℂ)*s^k

theorem residual_real (w : Scale m T z) (hd : |D| < 1/32) :
    residual m T z D = ↑(rescaled m T D - leading z D) := by
  have he := (rescaled_sum w (D:=D) (by linarith)).sub (leading_sum w hd)
  rw [residual,← he.tsum_eq,Complex.ofReal_tsum]
  exact tsum_congr fun k => by simp [deviation,sub_mul]

theorem residual_bound (w : Domain m T z) : AnalyticBound (residual m T z) 0 (1/32)
    (4*L*err m z) := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).mul_left (L*err m z)
  have he (k : ℕ) (s : ℂ) (hs : s ∈ Metric.ball (0:ℂ) (1/32)) :
      ‖(deviation m T z k:ℂ)*s^k‖ ≤ L*err m z*(3/4)^k := by
    have hr : ‖s‖ < 1/32 := by simpa using hs
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (majorant w.toRange w.tilt_small k) (by positivity)).trans ?_
    rw [mul_assoc,← mul_pow]
    have := L_pos
    have := err_pos w.toScale
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  constructor
  · exact Complex.differentiableOn_tsum_of_summable_norm
      (F := fun k s => (deviation m T z k:ℂ)*s^k) hh.summable (by intro;fun_prop)
      Metric.isOpen_ball he
  intro s hs
  unfold residual
  refine (tsum_of_norm_bounded hh (fun k => he k s hs)).trans_eq ?_
  norm_num;ring
end
end HeatKernel.FirstFoot.Layer
