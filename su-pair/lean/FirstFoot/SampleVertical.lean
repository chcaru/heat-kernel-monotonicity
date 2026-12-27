/-
Integrating a holomorphic periodic function on any vertical period gives the same value.
-/
import FirstFoot.SampleDivide

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

open Set MeasureTheory
open scoped Interval

variable {F : ℂ → ℂ}

theorem primitive_entire (hd : Differentiable ℂ F) (z : ℂ) :
    HasDerivAt (primitive F) (F z) z := by
  have he := primitive_deriv (hd.continuous.comp Complex.continuous_ofReal)
    (x := z.re) (show |z.im| < |z.im|+1 by linarith) hd.differentiableOn
  rwa [show pt z.re z.im = z from Complex.re_add_im _] at he

theorem period_integral (F : ℂ → ℂ) (x : ℝ) :
    primitive F ((x:ℂ)+turn) - primitive F x =
      Complex.I * ∫ t in (0:ℝ)..2*π, F (pt x t) := by
  simp [primitive,Complex.wedgeIntegral,turn,pt]

theorem Rolls.step (hr : Rolls F) (z : ℂ) : F (z+turn) = F z := by
  simpa using hr z 1

theorem vertical_eq (hd : Differentiable ℂ F) (hr : Rolls F) (x y : ℝ) :
    (∫ t in (0:ℝ)..2*π, F (pt x t)) = ∫ t in (0:ℝ)..2*π, F (pt y t) := by
  let G (z : ℂ) := primitive F (z+turn) - primitive F z
  have hg (z : ℂ) : HasDerivAt G 0 z := by
    have hh := ((primitive_entire hd (z+turn)).comp_add_const z turn).sub (primitive_entire hd z)
    rwa [hr.step,sub_self] at hh
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← period_integral,← period_integral]
  exact is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt) (fun z => (hg z).deriv)
    (x:ℂ) (y:ℂ)

def mode (F : ℂ → ℂ) (k : ℤ) (z : ℂ) := Complex.exp (-(k:ℂ)*z) * F z
def coeff (F : ℂ → ℂ) (k : ℤ) :=
  (1/(2*π) : ℝ) • ∫ t in (0:ℝ)..2*π, mode F k (pt 0 t)

theorem mode_diff (hd : Differentiable ℂ F) (k : ℤ) : Differentiable ℂ (mode F k) := by
  unfold mode
  fun_prop

theorem mode_rolls (hr : Rolls F) (k : ℤ) : Rolls (mode F k) := by
  intro z j
  rw [mode,mode,hr z j,mul_add,show -(k:ℂ)*(j*turn) = ((-k*j:ℤ):ℂ)*turn by push_cast; ring,
    Complex.exp_add,turn,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem coeff_le (hd : Differentiable ℂ F) (hr : Rolls F) (k : ℤ) (x M : ℝ)
    (h : ∀ t, exp (-(k:ℝ)*x) * ‖F (pt x t)‖ ≤ M) : ‖coeff F k‖ ≤ M := by
  have hb (t : ℝ) : ‖mode F k (pt x t)‖ ≤ M := by
    simpa [mode,norm_mul,Complex.norm_exp] using h t
  have hp : 0 < 2*π := by positivity
  unfold coeff
  rw [vertical_eq (mode_diff hd k) (mode_rolls hr k) 0 x,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(2*π))]
  refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t _ => hb t)) (by positivity)).trans (le_of_eq ?_)
  rw [sub_zero,abs_of_pos hp]
  field_simp

end Sampling

end
end HeatKernel.FirstFoot
