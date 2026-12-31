/-
Orthogonal operators of left multiplication, right multiplication and reversal about a rotation.
-/
import PolarHeat.ConnectedRotations

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

def left (x : SO ι) : Mat ι →L[ℝ] Mat ι :=
  (ContinuousLinearMap.mul ℝ (Mat ι)) x.val

def right (x : SO ι) : Mat ι →L[ℝ] Mat ι :=
  (ContinuousLinearMap.mul ℝ (Mat ι)).flip x.val

def transposition : Mat ι →L[ℝ] Mat ι :=
  (transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap

def reversal (x : SO ι) : Mat ι →L[ℝ] Mat ι :=
  (right x).comp ((left x).comp transposition)

lemma left_eq (x : SO ι) (A : Mat ι) : left x A = x.val * A := rfl

lemma right_eq (x : SO ι) (A : Mat ι) : right x A = A * x.val := rfl

lemma reversal_eq (x : SO ι) (A : Mat ι) : reversal x A = x.val * Aᵀ * x.val := rfl

lemma reversal_norm (x : SO ι) (A : Mat ι) : ‖reversal x A‖ = ‖A‖ := by
  rw [reversal_eq,mul_right_norm,mul_left_norm,transpose_norm]

end
end PolarHeat.RotationGroup
