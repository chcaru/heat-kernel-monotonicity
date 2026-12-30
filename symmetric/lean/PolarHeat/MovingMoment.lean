/-
Smooth moving-center transport integrals and the radial Euler equation.
-/
import PolarHeat.TransportEquation

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open Geometry MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x y : E} {n : ℕ}

def chord (n : ℕ) (u : E → ℝ) (x y : E) :=
  moment n (fun z => u (x+z)) (y-x)

open scoped unitInterval

theorem chord_smooth (h : ContDiff ℝ ∞ u) (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (chord n u)) := by
  let A : E × E → C(I,E) := fun z =>
    (ContinuousLinearMap.const ℝ I) z.1 + ramp (z.2-z.1)
  have ha : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hh := (ContinuousMap.evalCLM ℝ (1:I) (M := ℝ)).contDiff.comp
    (integrate.contDiff.comp ((act (timePower ℝ n)).contDiff.comp
    ((post_smooth h).comp ha)))
  have he : Function.uncurry (chord n u) = (ContinuousMap.evalCLM ℝ (1:I) (M := ℝ)) ∘
      (integrate ∘ ((act (timePower ℝ n)) ∘ (post h.continuous ∘ A))) := by
    funext z
    change _ = primitive (act (timePower ℝ n) (post h.continuous (A z))) 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    let t : I := ⟨r,hr⟩
    change r^n • u (z.1 + r • (z.2-z.1)) =
      ((clamp r:ℝ)^n) • u (z.1 + ramp (z.2-z.1) (clamp r))
    rw [ramp_apply,show clamp r = t from Set.projIcc_of_mem _ hr]
  rw [he]
  exact hh

theorem chord_law (h : ContDiff ℝ ∞ u) (n : ℕ) (x y : E) :
    fderiv ℝ (chord n u x) y (y-x) + ((n:ℝ)+1) * chord n u x y = u y := by
  have hs : ContDiff ℝ ∞ (fun z => u (x+z)) := h.comp (contDiff_const (c := x) |>.add contDiff_id)
  have hh := moment_equation hs n (y-x)
  have hd := fderiv_comp y ((moment_smooth hs n).differentiable (by simp) (y-x))
    (show DifferentiableAt ℝ (fun z => z-x) y by fun_prop)
  rw [show chord n u x = moment n (fun z => u (x+z)) ∘ (fun z => z-x) from rfl,hd,
    ContinuousLinearMap.comp_apply,fderiv_fun_sub (show DifferentiableAt ℝ (fun v : E => v) y from differentiableAt_id) (differentiableAt_const _)]
  simpa [Function.comp_def,chord] using! hh
end
end PolarHeat.Stratum
