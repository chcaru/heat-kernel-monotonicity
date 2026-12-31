/-
The infinitesimal action on two-vectors is the sum of the actions on the two indices.
-/
import PolarHeat.BlockColumns
import PolarHeat.CommutatorCalculus

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

def alt (ι : Type) : Mat ι →ₗ[ℝ] Mat ι where
  toFun A := A - Aᵀ
  map_add' A B := by rw [transpose_add]; abel
  map_smul' r A := by simp [smul_sub]

omit [Fintype ι] in
lemma alt_unit (a b : ι) : alt ι (unitM a b) = (blade a b).val := by
  change single a b (1:ℝ) - (single a b 1)ᵀ = _
  rw [transpose_single]
  rfl

lemma act_blade (u : Alg ι) (a b : ι) : ⁅u.val,(blade a b).val⁆ =
    alt ι (u.val * unitM a b) - alt ι (u.val * unitM b a) := by
  change u.val * (unitM a b - unitM b a) - (unitM a b - unitM b a) * u.val =
    (u.val * unitM a b - (u.val * unitM a b)ᵀ) -
      (u.val * unitM b a - (u.val * unitM b a)ᵀ)
  rw [transpose_mul,transpose_mul,skew_transpose,Matrix.mul_neg,Matrix.mul_neg,
    Matrix.mul_sub,Matrix.sub_mul]
  simp only [unitM,transpose_single]
  abel

end
end PolarHeat.RotationGroup
