/-
The logistic factor has no pole in the open strip. Its imaginary part gives the line kernel.
-/
import FirstFoot.ContourPlane
import FirstFoot.CircleFold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

def phi (b : ℝ) (z : ℂ) := (1 + Complex.exp (z-b))⁻¹

theorem phi_im (b x t : ℝ) :
    (phi b (pt x t)).im = -(sin t/2) * Circle.k (cos t) (b-x) := by
  have hi : exp (x-b)*exp (b-x) = 1 := by
    rw [← exp_add, show x-b+(b-x) = 0 by ring, exp_zero]
  have he : Complex.normSq (1 + Complex.exp (pt x t-b)) =
      2*exp (x-b)*(cosh (b-x)+cos t) := by
    simp [Complex.normSq_apply, Complex.exp_re, Complex.exp_im,cosh_eq,neg_sub]
    linear_combination exp (x-b)^2 * (sin_sq_add_cos_sq t) - hi
  rw [phi,Complex.inv_im,he]
  simp only [Complex.add_im, Complex.one_im, Complex.exp_im, Complex.sub_re, re,
    Complex.ofReal_re, Complex.sub_im, im, Complex.ofReal_im, sub_zero, zero_add,Circle.k]
  simp only [div_eq_mul_inv,mul_inv_rev]
  have h := mul_inv_cancel₀ (exp_pos (x-b)).ne'
  linear_combination -(sin t * 2⁻¹ * (cosh (b-x)+cos t)⁻¹) * h

theorem pole {z : ℂ} {b : ℝ} (h : 1 + Complex.exp (z-b) = 0) :
    z.re = b ∧ π ≤ |z.im| := by
  have he := eq_neg_of_add_eq_zero_right h
  have hn := congrArg norm he
  simp only [Complex.norm_exp,Complex.sub_re,Complex.ofReal_re,norm_neg,norm_one,
    exp_eq_one_iff,sub_eq_zero] at hn
  refine ⟨hn,?_⟩
  by_contra! hc
  have hcos := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg z.im) le_rfl hc
  have hv := congrArg Complex.re he
  simp [Complex.exp_re,hn] at hv
  rw [cos_abs,cos_pi,hv] at hcos
  exact lt_irrefl _ hcos

theorem phi_real {z : ℂ} {b : ℝ} (h : z.im = 0 ∨ z.im = π) : (phi b z).im = 0 := by
  rw [phi,Complex.inv_im]
  rcases h with h|h <;> simp [Complex.exp_im,h]

open Metric

theorem safe {x t b : ℝ} (ht : t ∈ Icc 0 π) (hc : t = π → x ≠ b) :
    |t| < √((b-x)^2+π^2) := by
  rw [abs_of_nonneg ht.1]
  refine (lt_sqrt ht.1).2 ?_
  rcases ht.2.eq_or_lt with he|he
  · subst t
    linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr (hc rfl).symm)]
  nlinarith only [sq_nonneg (b-x), ht.1, he]

theorem ball_safe {x b : ℝ} {z : ℂ} (hz : z ∈ ball (x:ℂ) (√((b-x)^2+π^2))) :
    1 + Complex.exp (z-b) ≠ 0 := by
  intro he
  obtain ⟨hre,him⟩ := pole he
  rw [mem_ball,Complex.dist_eq_re_im,hre,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hz
  apply (not_le_of_gt hz)
  exact sqrt_le_sqrt (add_le_add le_rfl (by
    simpa using pow_le_pow_left₀ pi_pos.le him 2))

variable {F : ℂ → ℂ}

def tested (F : ℂ → ℂ) (b : ℝ) (z : ℂ) := F z * phi b z

theorem tested_diff (hF : Differentiable ℂ F) (b x : ℝ) :
    DifferentiableOn ℂ (tested F b) (ball (x:ℂ) (√((b-x)^2+π^2))) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  exact (hF z).mul (DifferentiableAt.inv (by fun_prop) (ball_safe hz))

theorem tested_cont (hF : Differentiable ℂ F) (b : ℝ) :
    Continuous fun x : ℝ => tested F b x := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx : (x:ℂ) ∈ ball (x:ℂ) (√((b-x)^2+π^2)) := mem_ball_self (by positivity)
  exact ((tested_diff hF b x).continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).comp
    Complex.continuous_ofReal.continuousAt

theorem tested_deriv (hF : Differentiable ℂ F) {x t b : ℝ}
    (ht : t ∈ Icc 0 π) (hc : t = π → x ≠ b) :
    HasDerivAt (primitive (tested F b)) (tested F b (pt x t)) (pt x t) :=
  primitive_deriv (tested_cont hF b) (safe ht hc) (tested_diff hF b x)

end Contour

end
end HeatKernel.FirstFoot
