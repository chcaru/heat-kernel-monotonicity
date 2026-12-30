/-
The differential on ordered tangent tuples sends horizontal lifts to horizontal lifts.
-/
import PolarHeat.ConnectionPull
import PolarHeat.TupleDerivative

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option synthInstance.maxHeartbeats 130000

theorem horizontal_push {n : ℕ} (q : Args E (n+1))
    (p : Positive (g q.1)) (r : Pull g h ϕ q.1) :
    fderiv ℝ (push ϕ) (tail q) (horizontal g q) = horizontal h (push ϕ q) := by
  rw [(push_derivative (q := tail q) r.smooth).2]
  refine Prod.ext rfl (funext fun i => ?_)
  change fderiv ℝ ϕ q.1 (-symbols g q.1 (q.2 0) (q.2 i.succ)) +
    fderiv ℝ (fderiv ℝ ϕ) q.1 (q.2 0) (q.2 i.succ) =
    -symbols h (ϕ q.1) (fderiv ℝ ϕ q.1 (q.2 0)) (fderiv ℝ ϕ q.1 (q.2 i.succ))
  rw [map_neg,change p r]
  abel

end Tensor
end
end PolarHeat.Geometry
