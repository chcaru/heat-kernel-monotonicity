/-
A bilateral exponential series at all real tilts and its holomorphic derivative.
-/
import FirstFoot.ContourSeries
import FirstFoot.LaurentTilt
import Mathlib.Analysis.Calculus.SmoothSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

open Laurent

def Rapid (f : ℤ → ℝ) := ∀ x, Summable (stretch x f)

def term (c : ℝ) (f : ℤ → ℝ) (k : ℤ) (z : ℂ) :=
  (f k : ℂ) * Complex.exp ((k:ℂ)*(z-c))

def series (c : ℝ) (f : ℤ → ℝ) (z : ℂ) := ∑' k, term c f k z

variable {c : ℝ} {f : ℤ → ℝ}

theorem expand (c : ℝ) (f : ℤ → ℝ) (x t : ℝ) :
    series c f (pt x t) = fourier (stretch (x-c) f) t := by
  refine tsum_congr fun k => ?_
  rw [term,tone,stretch,Complex.ofReal_mul,Complex.ofReal_exp,mul_comm _ (f k:ℂ),
    mul_assoc,← Complex.exp_add]
  congr 2
  simp [pt]
  ring

theorem real_edges (hf : Rapid f) (z : ℂ) (hz : z.im = 0 ∨ z.im = π) :
    (series c f z).im = 0 := by
  have he : pt z.re z.im = z := Complex.re_add_im z
  rw [← he,expand]
  refine (imaginary_modes (hf _) _).unique (hasSum_zero.congr_fun fun k => ?_)
  rcases hz with h|h <;> simp [h,sin_int_mul_pi]

theorem term_norm (z : ℂ) (k : ℤ) :
    ‖term c f k z‖ = |stretch (z.re-c) f k| := by
  rw [term,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    stretch,abs_mul,abs_of_pos (exp_pos _)]
  simp [mul_comm]

theorem term_sum (hf : Rapid f) (c : ℝ) (z : ℂ) :
    HasSum (fun k => term c f k z) (series c f z) :=
  (Summable.of_norm_bounded (hf (z.re-c)).abs fun k => (term_norm z k).le).hasSum

theorem term_deriv (c : ℝ) (f : ℤ → ℝ) (k : ℤ) (z : ℂ) :
    HasDerivAt (term c f k) (term c (D f) k z) z := by
  have h := (((hasDerivAt_id' z).sub_const (c:ℂ)).const_mul (k:ℂ)).cexp.const_mul (f k:ℂ)
  refine h.congr_deriv ?_
  simp only [term,D,Complex.ofReal_mul,Complex.ofReal_intCast]
  ring

theorem term_bound {w z : ℂ} (k : ℤ) (hw : w ∈ Metric.ball z 1) :
    ‖term c f k w‖ ≤ |stretch (z.re-c-1) f k| + |stretch (z.re-c+1) f k| := by
  have hh := (Complex.abs_re_le_norm (w-z)).trans_lt (show ‖w-z‖ < 1 by
    rwa [Metric.mem_ball,dist_eq_norm] at hw)
  rw [Complex.sub_re,abs_lt] at hh
  rw [term_norm]
  simp only [stretch,abs_mul,abs_of_pos (exp_pos _)]
  rcases le_total (k:ℝ) 0 with hk|hk
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
      (abs_nonneg _)) (by positivity)
    exact mul_le_mul_of_nonpos_left (by linarith [hh.1]) hk
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ?_) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (by linarith [hh.2]) hk

theorem differentiated (hf : Rapid f) (hd : Rapid (D f)) (c : ℝ) (z : ℂ) :
    HasDerivAt (series c f) (series c (D f) z) z := by
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  exact hasDerivAt_tsum_of_isPreconnected (g := term c f) (g' := term c (D f))
    ((hd (z.re-c-1)).abs.add (hd (z.re-c+1)).abs)
    Metric.isOpen_ball (convex_ball z 1).isPreconnected
    (fun k w _ => term_deriv c f k w) (fun k w hw => term_bound k hw) hz
    (term_sum hf c z).summable hz

end Contour

end
end HeatKernel.FirstFoot
