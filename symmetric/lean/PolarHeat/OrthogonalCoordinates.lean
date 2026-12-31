/-
Rotation matrices as orthogonal transformations of ordinary Euclidean space.
-/
import PolarHeat.RotationTopology
import PolarHeat.GrassmannColumns
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

abbrev Vec (ι : Type) := EuclideanSpace ℝ ι
abbrev Rigid (ι : Type) [Fintype ι] : Type := Vec ι ≃ₗᵢ[ℝ] Vec ι

def matrix (R : Rigid ι) : Mat ι :=
  let B := (EuclideanSpace.basisFun ι ℝ).toBasis
  LinearMap.toMatrix B B R.toLinearMap

lemma entry (R : Rigid ι) (i j : ι) :
    matrix R i j = R (EuclideanSpace.single j 1) i := by
  rw [matrix,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  simp

lemma mat_mul (R S : Rigid ι) : matrix (R * S) = matrix R * matrix S :=
  LinearMap.toMatrix_mul (EuclideanSpace.basisFun ι ℝ).toBasis R.toLinearMap S.toLinearMap

lemma mat_one : matrix (1 : Rigid ι) = 1 := by
  ext i j
  simp [entry,PiLp.single_apply,one_apply]

def column (A : Mat ι) (j : ι) : Vec ι := WithLp.toLp 2 (A.col j)

omit [DecidableEq ι] in
lemma col_inner (A : Mat ι) (i j : ι) : ⟪column A i,column A j⟫ = (Aᵀ * A) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
  rfl

lemma col_eq (R : Rigid ι) (j) : column (matrix R) j = R (EuclideanSpace.single j 1) := by
  ext i;exact entry R i j

lemma mat_orth (R : Rigid ι) : matrix R ∈ orthogonalGroup ι ℝ := by
  apply (mem_orthogonalGroup_iff' _ _).mpr
  ext i j
  rw [← col_inner,col_eq,col_eq,R.inner_map_map,EuclideanSpace.inner_single_left]
  simp [one_apply,PiLp.single_apply]

lemma realized (x : SO ι) : ∃ R, matrix R = x.val := by
  have e (i j : ι) : ⟪EuclideanSpace.single i (1:ℝ),EuclideanSpace.single j 1⟫ =
      ⟪column x.val i,column x.val j⟫ := by
    rw [col_inner,left_inverse,EuclideanSpace.inner_single_left]
    simp [one_apply,PiLp.single_apply]
  obtain ⟨R,h⟩ := Grassmann.frame_extension _ _ e univ
  refine ⟨R,?_⟩
  ext i j
  rw [entry]
  exact congrArg (fun z : Vec ι => z i) (h j (mem_univ _))

end
end PolarHeat.RotationGroup
