/-
Smoothness on the ordered tangent tuples, at every order.
-/
import PolarHeat.HorizontalDerivative

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 130000

theorem smooth_covariant {u : E → ℝ} {n : ℕ} (q : Args E n)
    (hg : ContDiffAt ℝ ∞ g q.1) (hp : Positive (g q.1))
    (hu : ContDiffAt ℝ ∞ u q.1) :
    ContDiffAt ℝ ∞ (covariant g u n) q := by
  induction n with
  | zero => exact hu.comp q contDiffAt_fst
  | succ n ih =>
    have hd := (ih (tail q) hg hp hu).fderiv_right (m := ∞) (by simp)
    exact (hd.comp q (smooth_tail q)).clm_apply (smooth_horizontal q hg hp)

end Tensor
end
end PolarHeat.Geometry
