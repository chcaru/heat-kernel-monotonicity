/-
Skew adjointness of the commutator in the actual tangent metric.
-/
import PolarHeat.RotationModel
import PolarHeat.MidpointPlane
import PolarHeat.FrequencyRecovery

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma action_skew (a : Alg ι) (U V : Mat ι) :
    ⟪⁅a.val,U⁆,V⟫ = -⟪U,⁅a.val,V⁆⟫ := by
  rw [Ring.lie_def,Ring.lie_def,inner_sub_left,inner_sub_right,dot,dot,dot,dot,
    transpose_mul,transpose_mul,skew_transpose,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_neg,trace_neg,trace_neg,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm a.val,Matrix.mul_assoc]
  ring

lemma action_square (a : Alg ι) (U V : Mat ι) :
    ⟪⁅a.val,⁅a.val,U⁆⁆,V⟫ = ⟪U,⁅a.val,⁅a.val,V⁆⁆⟫ := by
  rw [action_skew,action_skew,neg_neg]

lemma middle_norm (a : Alg ι) (B : Mat ι) :
    ‖middle a.val B‖ = ‖fderiv ℝ NormedSpace.exp a.val B‖ := by
  rw [middle_eq]
  exact (mul_right_norm (expo ((-(1/2:ℝ)) • a)) _).trans
    (mul_left_norm (expo ((-(1/2:ℝ)) • a)) _)

end
end PolarHeat.RotationGroup
