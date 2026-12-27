/-
The coefficients and the divergence formula use the very same
Riemannian metric as path length. The chart identity holds on the
whole parameter domain, including those values outside the local
diffeomorphism where one has only a pullback tensor.
-/
import MetricHeat.Riemann
import MetricHeat.Chain
import MetricHeat.Laplacian
import Mathlib.Geometry.Manifold.Riemannian.PathELength

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Manifold
open scoped Manifold InnerProductSpace ENNReal
variable {d : ℕ} {B : Fin d → Mat n}

set_option backward.isDefEq.respectTransparency false in
theorem Axes.inner (h : Axes B) (g : SU n) :
    letI := h.atlasData
    letI := h.bundle
    ∀ v w : TangentSpace 𝓘(ℝ,Params d) g, ⟪v,w⟫_ℝ =
      dot (mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun a : SU n => a.val) g v)
        (mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun a : SU n => a.val) g w) := by
  intro v w
  rfl

theorem Axes.metric_eq (h : Axes B) (g : SU n) (x : Params d) (i j : Fin d) :
    letI := h.atlasData
    letI := h.bundle
    let D := mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Params d) (h.patch g) x
    h.metric g x i j = ⟪D (direction i),D (direction j)⟫_ℝ := by
  letI := h.atlasData
  letI := h.bundle
  have hd := (h.smoothPatch g).mdifferentiable (by simp) x
  dsimp only
  rw [h.inner,h.chain _ _ _ hd,h.chain _ _ _ hd]
  rfl

theorem Axes.enorm_deriv (h : Axes B) (γ : ℝ → SU n) (s : ℝ) :
    letI := h.atlasData
    letI := h.bundle
    MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) γ s →
    ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Params d) γ s 1‖ₑ =
      ENNReal.ofReal (Real.sqrt (speedSq (deriv (fun r => (γ r).val) s))) := by
  letI := h.atlasData
  letI := h.bundle
  intro hd
  rw [← ofReal_norm,norm_eq_sqrt_real_inner,h.inner,h.chain _ _ _ hd,dot_self]
  rfl

end
end HeatKernel.FirstFoot.MetricHeat
