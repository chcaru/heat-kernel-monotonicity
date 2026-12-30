/-
Change of coordinates law for the Levi-Civita connection, in two arbitrary directions.
-/
import PolarHeat.ChristoffelMap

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

set_option maxHeartbeats 900000 in
theorem change (p : Positive (g x)) (r : Pull g h ϕ x) (v w : E) :
    fderiv ℝ ϕ x (symbols g x v w) =
      symbols h (ϕ x) (fderiv ℝ ϕ x v) (fderiv ℝ ϕ x w) +
      fderiv ℝ (fderiv ℝ ϕ) x v w := by
  apply r.pos.invertible.injective
  ext y
  obtain ⟨u,rfl⟩ := r.onto y
  have hs := r.smooth.isSymmSndFDerivAt (by simp)
  rw [r.metric.self_of_nhds,map_add,_root_.add_apply,identity p,identity r.pos,
    r.derivative,r.derivative,r.derivative,hs w v,hs u v,hs u w]
  rw [r.pos.symm (fderiv ℝ (fderiv ℝ ϕ) x v u)]
  ring

end Tensor
end
end PolarHeat.Geometry
