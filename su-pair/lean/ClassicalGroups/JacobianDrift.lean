/-
The entire angular generator on power sums now matches the group
calculation, with the same coefficient in time.
-/
import ClassicalGroups.GapProduct

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

theorem dir_mul {f g : Coord r → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin r) (θ : Coord r) :
    dir (fun x => f x * g x) i θ = dir f i θ * g θ + f θ * dir g i θ := by
  have ha := (slice_deriv hf θ i (θ i)).fun_mul (slice_deriv hg θ i (θ i))
  simpa only [dir,slice,Function.update_eq_self] using! ha.deriv

theorem lap_prod {W g f : Coord r → ℝ} (hw : ContDiff ℝ 1 W) (hg : ContDiff ℝ 1 g)
    (hf : ContDiff ℝ 2 f) (θ : Coord r) :
    lap (fun y => W y * g y ^ 2) f θ =
      g θ ^ 2 * lap W f θ + 2 * g θ * W θ * dot g f θ := by
  rw [lap_eq,lap_eq,dot,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : (fun y => W y * g y ^ 2 * dir f i y) =
      (fun y => (g y * g y) * (W y * dir f i y)) := by funext; ring
  have hg' := hg.differentiable one_ne_zero
  have hh : Differentiable ℝ (fun y => W y * dir f i y) :=
    (hw.mul (dir_smooth hf i)).differentiable one_ne_zero
  rw [divPart,he,dir_mul (hg'.fun_mul hg') hh,dir_mul hg' hg',divPart]
  ring

variable (G : Family) (k : ℕ)

theorem radial_moment (θ : Coord r) : lap G.jacobian (mAngle G k) θ =
    G.jacobian θ * ((k+1:ℝ) * driftAt G (coords θ) k) := by
  unfold jacobian
  rw [lap_prod G.plain_smooth denom_smooth (smooth_mAngle G k),
    basic_lap,gap_deriv,driftAt]
  ring
end Polar
end
end HeatKernel.ClassicalGroups
