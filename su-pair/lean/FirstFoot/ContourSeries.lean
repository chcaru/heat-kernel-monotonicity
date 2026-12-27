/-
Complex evaluation of an absolutely summable Laurent series on a circle.
-/
import FirstFoot.ContourPlane
import FirstFoot.LaurentSigns
import FirstFoot.Orthogonal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

open Laurent

def tone (t : ℝ) (k : ℤ) := Complex.exp (pt 0 (k*t))

theorem tone_add (t : ℝ) (i j : ℤ) : tone t (i+j) = tone t i * tone t j := by
  unfold tone
  rw [← Complex.exp_add]
  simp [pt,add_mul]

@[simp] theorem tone_zero (t : ℝ) : tone t 0 = 1 := by simp [tone,pt]
@[simp] theorem tone_norm (t : ℝ) (k : ℤ) : ‖tone t k‖ = 1 := by
  rw [tone,Complex.norm_exp,re,exp_zero]

def fourier (f : ℤ → ℝ) (t : ℝ) := ∑' k : ℤ, (f k : ℂ) * tone t k

variable {f g : ℤ → ℝ} {t : ℝ}

theorem modes (hf : Summable f) (t : ℝ) :
    HasSum (fun k => (f k : ℂ) * tone t k) (fourier f t) := by
  apply Summable.hasSum
  exact Summable.of_norm_bounded hf.norm fun i => by simp

theorem prod {a b : ℤ → ℂ} {v w : ℂ} (ha : HasSum a v) (hb : HasSum b w) :
    HasSum (fun z : ℤ × ℤ => a z.1 * b z.2) (v*w) := by
  apply ha.mul hb
  exact summable_norm_iff.mp (ha.summable.norm.mul_norm hb.summable.norm)

theorem mul (hf : Summable f) (hg : Summable g) (t : ℝ) :
    fourier (conv f g) t = fourier f t * fourier g t := by
  have ha := modes hf t
  have hb := modes hg t
  have he := prod ha hb
  refine (modes (conv_summable hf hg) t).unique (sum_diagonal he fun n => ?_)
  have hc : HasSum (fun i : ℤ => ((f i * g (n-i) : ℝ) : ℂ)) (conv f g n : ℂ) :=
    Complex.hasSum_ofReal.mpr (conv_sum hf hg n)
  refine (hc.mul_right (tone t n)).congr_fun fun i => ?_
  have ht : tone t i * tone t (n-i) = tone t n := by rw [← tone_add, show i+(n-i) = n by ring]
  rw [Complex.ofReal_mul,← ht]
  ring

theorem real_modes (hf : Summable f) (t : ℝ) :
    HasSum (fun k : ℤ => f k * cos (k*t)) (fourier f t).re := by
  refine (Complex.hasSum_re (modes hf t)).congr_fun fun k => ?_
  simp [tone, Complex.exp_re]

theorem imaginary_modes (hf : Summable f) (t : ℝ) :
    HasSum (fun k : ℤ => f k * sin (k*t)) (fourier f t).im := by
  refine (Complex.hasSum_im (modes hf t)).congr_fun fun k => ?_
  simp [tone, Complex.exp_im]

theorem average (hf : Summable f) :
    (∫ t in Ioo 0 π, (fourier f t).re) = f 0 * π := by
  let μ := volume.restrict (Ioo 0 π)
  let F := fun (j : ℤ) (t : ℝ) => f j * cos (j*t)
  have hi (j : ℤ) : Integrable (F j) μ := by
    have hc : Continuous (F j) := by unfold F; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hp : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have hs : Summable (fun j => ∫ t, ‖F j t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hf.abs.mul_right (∫ _, (1:ℝ) ∂μ))
    intro j
    rw [← integral_const_mul]
    apply integral_mono (hi j).norm (hp.const_mul _)
    intro t
    simp only [F,Real.norm_eq_abs,abs_mul,mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hh := hasSum_integral_of_summable_integral_norm hi hs
  have he : (fun t => ∑' j, F j t) = fun t => (fourier f t).re :=
    funext fun t => (real_modes hf t).tsum_eq
  rw [he] at hh
  refine hh.unique ((hasSum_ite_eq (0:ℤ) (f 0 * π)).congr_fun fun j => ?_)
  simp only [F,μ,integral_const_mul]
  have ho := Sine.orth_cos j
  rw [Sine.integrate] at ho
  rw [ho]
  split
  next h => rw [h]
  simp

end Contour

end
end HeatKernel.FirstFoot
