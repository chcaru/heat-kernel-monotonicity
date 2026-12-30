/-
The centered projection is continuous and equivariant along every rotation orbit.
-/
import PolarHeat.ProjectionRotation

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

theorem centered_continuous : Continuous centered := by
  have hc : Continuous (fun A : Frame => A) := continuous_id
  exact (hc.matrix_mul hc.matrix_transpose).sub continuous_const

def projectorOrbit (h : Stiefel A) : Orbit (↥zeroTrace) where
  act := conjugate
  preserve := conjugate_inner
  irreducible := conjugate_irreducible
  f g := component (h.transform g)
  cont := (centered_continuous.comp (continuous_subtype_val.matrix_mul continuous_const)).subtype_mk _
  moves g k := by
    apply Subtype.ext
    refine ((h.transform k).equivariant g).trans ?_
    change centered (g.val * (k.val * A)) = centered (g.val * k.val * A)
    rw [Matrix.mul_assoc]

end
end PolarHeat.Grassmann
