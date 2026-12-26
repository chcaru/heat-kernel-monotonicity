/-
An integral recentering preserves the uniform estimates on both coefficient curves.
-/
import FirstFoot.ShiftProducts
import FirstFoot.GaussSeries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

theorem Tame.slide {f : Curve} (hf : Tame f) (p : ℤ) : Tame (fun y => FirstFoot.slide p (f y)) := by
  intro R x
  obtain ⟨u,hu,he⟩ := hf R x
  refine ⟨fun j => exp (-p*x)*u (j+p),(slide_sum hu p).mul_left _,fun j y hy => ?_⟩
  rw [stretch_slide,Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (he (j+p) y hy) (exp_pos _).le

def Series.move (U : Series) (p : ℤ) : Series where
  f y := slide p (U.f y)
  d y := slide p (U.d y)
  bound := U.bound.slide p
  bound_d := U.bound_d.slide p
  deriv i y := U.deriv (i+p) y

end Gaussian

end
end HeatKernel.FirstFoot
