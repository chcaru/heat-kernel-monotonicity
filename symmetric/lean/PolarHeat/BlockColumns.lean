/-
The infinitesimal rotation applied to a matrix unit.
-/
import PolarHeat.RotationDiagonal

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

abbrev angle (x : W n) (i) := x i / Real.sqrt 2

abbrev unitM (a b : ι) : Mat ι := single a b 1

lemma block_columns (x : W n) (i : Fin (n+1)) (d : Row n k) :
    (toral n k x).val * unitM (.inl (i,false)) d =
      -(angle x i • unitM (.inl (i,true)) d) ∧
    (toral n k x).val * unitM (.inl (i,true)) d =
      angle x i • unitM (.inl (i,false)) d := by
  simp only [show toral n k x = diagonal k x from rfl,diagonal,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Finset.sum_mul,Matrix.smul_mul,axis,unitM,blade_mul]
  simp [smul_ite,angle]

lemma fixed_column (x : W n) (b : Fin k) (d : Row n k) :
    (toral n k x).val * unitM (.inr b) d = 0 := by
  simp only [show toral n k x = diagonal k x from rfl,diagonal,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,Finset.sum_mul,Matrix.smul_mul,axis,unitM,blade_mul]
  simp

end
end PolarHeat.RotationGroup
