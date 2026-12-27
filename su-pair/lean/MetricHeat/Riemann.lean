/-
The Riemannian metric on the tangent bundle, in mathlib's smooth
category. It is the restriction of the Frobenius scalar product.
-/
import MetricHeat.Push
import MetricHeat.Pullback

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open Bundle Bornology
open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

set_option backward.isDefEq.respectTransparency false in
theorem Axes.pull_self (h : Axes B) (g : SU n) (v : Params d) :
    letI := h.atlasData
    pull 𝓘(ℝ,Params d) (fun y : SU n => y.val) (dotL n) g v v = ∑ i, (v i)^2 := by
  letI := h.atlasData
  exact (dot_self _).trans (h.push_norm g v)

set_option backward.isDefEq.respectTransparency false in
def Axes.riemann (h : Axes B) :
    letI := h.atlasData
    letI := h.manifold
    ContMDiffRiemannianMetric 𝓘(ℝ,Params d) ∞ (Params d)
      (fun g : SU n => TangentSpace 𝓘(ℝ,Params d) g) := by
  letI := h.atlasData
  letI := h.manifold
  refine { inner := pull 𝓘(ℝ,Params d) (fun y : SU n => y.val) (dotL n)
           symm := fun g v w => ?_
           pos := fun g v hv => ?_
           isVonNBounded := fun g => ?_
           contMDiff := smooth_pull h.inclusion (dotL n) }
  · exact dot_swap _ _
  · exact (h.pull_self g v).symm ▸ sum_squares_pos (v := (v : Params d)) hv
  change IsVonNBounded ℝ {v : Params d |
    pull 𝓘(ℝ,Params d) (fun y : SU n => y.val) (dotL n) g v v < 1}
  simp only [h.pull_self]
  exact bounded_squares d

@[implicit_reducible]
def Axes.bundle (h : Axes B) :
    letI := h.atlasData
    RiemannianBundle (fun g : SU n => TangentSpace 𝓘(ℝ,Params d) g) :=
  letI := h.atlasData
  letI := h.manifold
  ⟨h.riemann.toRiemannianMetric⟩

end
end HeatKernel.FirstFoot.MetricHeat
