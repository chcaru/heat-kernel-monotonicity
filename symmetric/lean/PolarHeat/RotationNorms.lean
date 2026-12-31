/-
Left and right multiplication and transpose preserve the Frobenius norm and inner product.
-/
import PolarHeat.RotationTopology

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma dot (A B : Mat ι) : ⟪A,B⟫ = (A * Bᵀ).trace := rfl

lemma mul_left_dot (x : SO ι) (A B : Mat ι) : ⟪x.val * A,x.val * B⟫ = ⟪A,B⟫ := by
  rw [dot,dot,transpose_mul,← Matrix.mul_assoc,trace_mul_comm _ x.valᵀ,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,left_inverse,Matrix.one_mul]

lemma mul_right_dot (x : SO ι) (A B : Mat ι) : ⟪A * x.val,B * x.val⟫ = ⟪A,B⟫ := by
  rw [dot,dot,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A,right_inverse,Matrix.mul_one]

lemma mul_left_norm (x : SO ι) (A : Mat ι) : ‖x.val * A‖ = ‖A‖ := by
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,mul_left_dot]

lemma mul_right_norm (x : SO ι) (A : Mat ι) : ‖A * x.val‖ = ‖A‖ := by
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,mul_right_dot]

lemma transpose_norm (A : Mat ι) : ‖Aᵀ‖ = ‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_sq,frobenius_sq,transpose_transpose,trace_mul_comm]

end
end PolarHeat.RotationGroup
