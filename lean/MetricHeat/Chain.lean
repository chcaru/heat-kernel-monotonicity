/-
Chain rule for the embedding, including paths and coordinate patches.
-/
import MetricHeat.Push

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

set_option backward.isDefEq.respectTransparency false in
theorem Axes.chain (h : Axes B) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → SU n) (x v : E) :
    letI := h.atlasData
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,Params d) f x →
    mfderiv 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) (fun g : SU n => g.val) (f x)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,Params d) f x v) =
      (fderiv ℝ (fun y => (f y).val) x v : Mat n) := by
  letI := h.atlasData
  intro hf
  have hi := h.inclusion.mdifferentiable (by simp)
  have he := mfderiv_comp x (hi (f x)) hf
  rw [mfderiv_eq_fderiv] at he
  exact (DFunLike.congr_fun he v).symm

theorem Axes.smoothPatch (h : Axes B) (g : SU n) :
    letI := h.atlasData
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,Params d) ∞ (h.patch g) :=
  h.from_ambient _ (h.patch_smooth g).contMDiff

end
end HeatKernel.FirstFoot.MetricHeat
