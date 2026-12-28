/-
Uniform holomorphic control of the relative logarithmic error.
-/
import ClassicalGroups.LeadRatio

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem fraction_bound (w : Domain m T z) :
    AnalyticBound (fraction m T z) 0 (1/32) (32*L*err m z) := by
  have he := residual_bound w
  have hp := err_pos w.toScale
  have := L_pos
  constructor
  · refine DifferentiableOn.div (he.1.mul (by fun_prop)) (by fun_prop) ?_
    intro s hs
    have hh := denominator w.toScale (s:=s) (by simpa using hs)
    apply norm_pos_iff.mp
    linarith
  intro s hs
  have hh : ‖s‖ < 1/32 := by simpa using hs
  rw [fraction,norm_div,norm_mul]
  refine (div_le_div₀ (by positivity) (mul_le_mul (he.2 s hs)
    (numerator w.toScale hh) (norm_nonneg _) (by positivity))
    (by norm_num : (0:ℝ) < 1/4) (denominator w.toScale hh)).trans_eq ?_
  ring

def offset (m : ℕ) (T z : ℝ) (s : ℂ) := Complex.log (1+fraction m T z s)

theorem offset_bound (w : Domain m T z) :
    AnalyticBound (offset m T z) 0 (1/32) (64*L*err m z) := by
  have he := fraction_bound w
  have h (s : ℂ) (hs : s ∈ Metric.ball (0:ℂ) (1/32)) :
      ‖fraction m T z s‖ ≤ 1/2 := by linarith [he.2 s hs,w.log_small]
  constructor
  · exact DifferentiableOn.clog (f:=fun s => 1+fraction m T z s)
      (DifferentiableOn.add (by fun_prop) he.1) fun s hs =>
        Complex.mem_slitPlane_of_norm_lt_one (by linarith [h s hs])
  intro s hs
  refine (Complex.norm_log_one_add_le (show ‖fraction m T z s‖ < 1 by linarith [h s hs])).trans ?_
  have hi := h s hs
  have ht := norm_nonneg (fraction m T z s)
  have hx : (1-‖fraction m T z s‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  nlinarith [he.2 s hs,mul_le_mul_of_nonneg_left hx (sq_nonneg ‖fraction m T z s‖)]

theorem log_identity (w : Domain m T z) (hd : |D| < 1/32) :
    restrictR (offset m T z) D = log (rescaled m T D) - log (leading z D) := by
  have hp := lead_pos w.toScale hd
  have hh := (fraction_bound w).2 D (by simpa [Real.norm_eq_abs] using hd)
  have hn : rescaled m T D ≠ 0 := by
    intro he
    have hv := fraction_eq w.toScale hd
    rw [he,zero_div,Complex.ofReal_zero,add_eq_zero_iff_eq_neg] at hv
    rw [← neg_eq_iff_eq_neg.mpr hv,norm_neg,norm_one] at hh
    linarith [w.log_small]
  rw [restrictR,offset,fraction_eq w.toScale hd,Complex.log_re,Complex.norm_real,Real.norm_eq_abs,
    log_abs,log_div hn hp.ne']
end
end HeatKernel.FirstFoot.Layer
