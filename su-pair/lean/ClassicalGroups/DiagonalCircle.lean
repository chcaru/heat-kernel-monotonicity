/-
A Cauchy estimate using the maximum of the real part of s/(1+s).
-/
import ClassicalGroups.LaguerreFunction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {R : ℝ} {s : ℂ}

theorem separate (h : ‖s‖ < 1) : 1+s ≠ 0 := by
  have hh := norm_sub_le_norm_add (1:ℂ) s
  rw [norm_one] at hh
  exact norm_pos_iff.mp (by linarith : 0 < ‖1+s‖)

theorem re_bound (h : ‖s‖ < 1) :
    (s/(1+s)).re ≤ ‖s‖/(1+‖s‖) := by
  rw [Complex.div_re,← add_div,div_le_div_iff₀ (Complex.normSq_pos.mpr (separate h)) (by positivity)]
  have he := Complex.normSq_eq_norm_sq s
  rw [Complex.normSq_apply] at he
  rw [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  have hx := mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm s)) (sub_nonneg.mpr h.le)
  nlinarith [congrArg (fun x => x * ‖s‖) he]

theorem gen_bound (ht : 0 < T) (h : ‖s‖ < 1) :
    ‖gen T s‖ ≤ exp (2*T*(‖s‖/(1+‖s‖))) / (1-‖s‖) := by
  rw [gen,norm_div,Complex.norm_exp,mul_div_assoc,Complex.mul_re]
  have hh := norm_sub_le_norm_add (1:ℂ) s
  rw [norm_one] at hh
  have hc := mul_le_mul_of_nonneg_left (re_bound h) (by positivity : 0 ≤ 2*T)
  refine div_le_div₀ (exp_pos _).le (exp_le_exp.mpr ?_) (by linarith) hh
  simpa using hc

theorem circle_bound (ht : 0 < T) (m : ℕ) (hl : 0 < R) (hh : R < 1) :
    ell m T ≤ (exp (2*T*(R/(1+R))) / (1-R)) / R^m := by
  have hf : DiffContOnCl ℂ (gen T) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    intro s hs
    have hv : ‖s‖ ≤ R := by simpa using (Metric.closure_ball_subset_closedBall hs)
    have hn := separate (hv.trans_lt hh)
    apply DifferentiableAt.differentiableWithinAt
    unfold gen
    fun_prop
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (C:=exp (2*T*(R/(1+R))) / (1-R)) m hl hf (by
      intro s hs
      have hv : ‖s‖ = R := by simpa using hs
      simpa only [hv] using gen_bound ht (hv.trans_lt hh))
  rw [gen_deriv ht,Complex.norm_real,Real.norm_eq_abs,← factorial_ell,mul_div_assoc] at he
  exact le_of_mul_le_mul_left ((le_abs_self _).trans he) (by positivity)
end
end HeatKernel.FirstFoot.Layer
