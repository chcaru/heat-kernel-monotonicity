/-
Cauchy estimates for the real logarithm, with no loss at the ends of the requested interval.
-/
import ClassicalGroups.LogDeviation

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {f : ℂ → ℂ} {C : ℝ}

theorem restrict_analytic (hf : AnalyticBound f 0 (1/32) C) (hd : |D| < 1/32) :
    AnalyticAt ℝ (restrictR f) D := by
  have hd' : (D:ℂ) ∈ Metric.ball (0:ℂ) (1/32) := by simpa [Real.norm_eq_abs] using hd
  have he := hf.1.analyticAt (Metric.isOpen_ball.mem_nhds hd')
  exact (Complex.reCLM.analyticAt _).comp
    ((he.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt D))

theorem restrict_jet (hf : DifferentiableOn ℂ f (Metric.ball 0 (1/32)))
    (hd : (D:ℂ) ∈ Metric.ball (0:ℂ) (1/32)) (k : ℕ) :
    iteratedDeriv k (restrictR f) D = (iteratedDeriv k f D).re := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ',← ih (hf.deriv Metric.isOpen_ball)]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [(Complex.continuous_ofReal.continuousAt (x:=D))
      (Metric.isOpen_ball.mem_nhds hd)] with x hx
    exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex.deriv

theorem restrict_bound (hf : AnalyticBound f 0 (1/32) C) (hd : |D| ≤ 1/64) (k : ℕ) :
    |iteratedDeriv k (restrictR f) D| ≤ k.factorial * C / (1/128)^k := by
  have hu : 1/128 + dist (D:ℂ) 0 < 1/32 := by
    rw [dist_zero_right,Complex.norm_real,Real.norm_eq_abs];linarith
  have he := Metric.closedBall_subset_ball' hu
  rw [restrict_jet hf.1 (he (Metric.mem_closedBall_self (by norm_num)))]
  refine (Complex.abs_re_le_norm _).trans
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
      (hf.1.diffContOnCl_ball he) ?_)
  exact fun s hs => hf.2 _ (he (Metric.sphere_subset_closedBall hs))

theorem kernel_positive (w : Domain m T z) (hd : |D| < 1/32) :
    0 < K m T D := by
  have he := fraction_eq w.toScale hd
  have hh := (fraction_bound w).2 D (by simpa [Real.norm_eq_abs] using hd)
  have hi : 0 < rescaled m T D / leading z D := by
    have ha := congrArg Complex.re he
    simp only [Complex.add_re,Complex.one_re,Complex.ofReal_re] at ha
    linarith [w.log_small,(abs_le.mp (Complex.abs_re_le_norm (fraction m T z D))).1]
  have hp := (div_pos_iff_of_pos_right (lead_pos w.toScale hd)).mp hi
  have hx := (div_pos_iff_of_pos_right
    (mul_pos (prefactor_pos _ w.pos) (ell_pos w.toScale))).mp hp
  have hn := sinc_pos (D:=D) (by linarith)
  exact pos_of_mul_pos_left hx (by unfold damp;positivity)
end
end HeatKernel.FirstFoot.Layer
