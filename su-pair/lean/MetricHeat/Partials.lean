/-
A coordinate partial derivative and its derivative on an axis. Local
C² regularity suffices, including for the iterated derivative of the
complexification used in the series proof.
-/
import MetricHeat.Coefficients

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

variable {d : ℕ} {F : Params d → ℝ}

def slope (F : Params d → ℝ) (j : Fin d) (x : Params d) :=
  fderiv ℝ F x (direction j)

theorem slope_along (h : ContDiffAt ℝ 2 F 0) (i j : Fin d) :
    DifferentiableAt ℝ (fun s : ℝ => slope F j (s • direction i)) 0 := by
  have h1 : ContDiffAt ℝ 1 (slope F j) 0 :=
    (h.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have h2 : DifferentiableAt ℝ (slope F j) ((0:ℝ) • direction i) := by
    rw [zero_smul]
    exact h1.differentiableAt one_ne_zero
  exact h2.comp 0 ((hasDerivAt_id' (0:ℝ)).smul_const (direction i)).differentiableAt

theorem slope_complex (h : ContDiffAt ℝ 2 F 0) (i : Fin d) :
    iteratedDeriv 2 (fun s : ℝ => (F (s • direction i) : ℂ)) 0 =
      ((deriv (fun s : ℝ => slope F i (s • direction i)) 0 : ℝ) : ℂ) := by
  have ht : Tendsto (fun s : ℝ => s • direction i) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (direction i)).continuousAt.tendsto
  have he : deriv (fun s : ℝ => (F (s • direction i) : ℂ)) =ᶠ[𝓝 (0:ℝ)]
      fun s => (slope F i (s • direction i) : ℂ) := by
    filter_upwards [ht.eventually (h.eventually (by simp))] with s hs
    have hd := (hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).smul_const (direction i))
    simp only [one_smul] at hd
    exact hd.ofReal_comp.deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  exact he.deriv_eq.trans (slope_along h i i).hasDerivAt.ofReal_comp.deriv

end
end HeatKernel.FirstFoot.MetricHeat
