/-
Uniform majorants in logarithmic time for the Gaussian coefficient curves.
-/
import FirstFoot.EdgeLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

def logKernel (k : ℕ) (y : ℝ) : Curve := fun s j => Gaussian.atom 0 k j y (exp s) 0

theorem log_tame (k : ℕ) (y : ℝ) : Tame (logKernel k y) := by
  intro R x
  let b := max |y| |x|
  refine ⟨_,(envelope_sum k (exp (-R)) b).mul_left (exp (-(y*x))),fun j s hs => ?_⟩
  have he : stretch x (logKernel k y s) j = exp (-(y*x))*Gaussian.atom 0 k j y (exp s) x := by
    simpa only [stretch,signed,wave,zero_mul,pow_zero,one_mul,logKernel] using
      shift_atom k 0 y (exp s) x j
  rw [he,norm_mul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (estimate _ _ _ (exp_pos _) (exp_le_exp.mpr (abs_le.mp hs).1) (le_max_left _ _)
      (le_max_right _ _)) (exp_pos _).le

theorem times_exp {f : Curve} (h : Tame f) : Tame (fun s => exp s • f s) := by
  intro R x
  obtain ⟨u,hu,he⟩ := h R x
  refine ⟨_,hu.mul_left (exp R),fun j s hs => ?_⟩
  rw [stretch_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr (abs_le.mp hs).2) (he j s hs)
    (norm_nonneg _) (exp_pos _).le

def logSeries (k : ℕ) (y : ℝ) : Series where
  f := logKernel k y
  d s := (-1:ℝ) • (exp s • logKernel (k+2) y s)
  bound := log_tame k y
  bound_d := (times_exp (log_tame (k+2) y)).scale _
  deriv j s := by
    have hd := (Real.hasDerivAt_exp s).neg.mul_const ((j+y)^2)
    refine (hd.exp.const_mul (wave 0 j * (j+y)^k)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · simp [logKernel,Gaussian.atom,pow_add]
      ring
    filter_upwards with u
    simp [logKernel,Gaussian.atom]

theorem log_moment (k : ℕ) (y : ℝ) :
    Gaussian.Represents (fun σ s x => exp (-(y*x))*moment σ k y (exp s) x) := by
  refine ⟨logSeries k y,fun σ s x => ?_⟩
  dsimp only
  rw [Wronskians.value,series_real,sub_zero,Complex.ofReal_re,totalSum,moment,← tsum_mul_left]
  exact tsum_congr fun j => (shift_atom k σ y (exp s) x j).symm

end Mixed

end
end HeatKernel.FirstFoot
