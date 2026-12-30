/-
Iterated derivatives on an affine line evaluate the full Fréchet jet on the repeated direction.
-/
import PolarHeat.StencilInequality

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Finset
namespace Stencil

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p v : E} {s : ℝ} {n j : ℕ} {h C B : ℝ}

theorem line_deriv (p v : E) (s : ℝ) :
    HasDerivAt (fun u : ℝ => p + u • v) v s := by
  simpa using (((hasDerivAt_id' s).smul_const v).const_add p)

theorem on_line (hf : ContDiffAt ℝ n f (p+s • v)) :
    iteratedDeriv n (fun u : ℝ => f (p+u • v)) s =
      iteratedFDeriv ℝ n f (p+s • v) (fun _ => v) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have h : iteratedDeriv n (fun u : ℝ => f (p+u • v)) =ᶠ[𝓝 s]
        fun u => iteratedFDeriv ℝ n f (p+u • v) (fun _ => v) := by
      filter_upwards [(line_deriv p v s).continuousAt.eventually (hf.eventually (by simp))]
        with u hu
      exact ih (hu.of_le (by simp))
    have hd := (hf.differentiableAt_iteratedFDeriv (m := n) (by norm_cast;omega)).hasFDerivAt
    have hl := hd.comp_hasDerivAt s (line_deriv p v s)
    let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) F (fun _ => v)
    have he := A.hasFDerivAt.comp_hasDerivAt s hl
    rw [iteratedDeriv_succ,h.deriv_eq,iteratedFDeriv_succ_apply_left]
    exact he.deriv
end Stencil
end
end PolarHeat.Geometry
