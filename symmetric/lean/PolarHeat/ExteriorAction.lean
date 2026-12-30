/-
The k-th exterior action in its orthonormal basis of increasing multi-indices.
-/
import PolarHeat.ExteriorGram
import Mathlib.LinearAlgebra.UnitaryGroup

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {n : Type} [LinearOrder n] [Fintype n] {k : ℕ}

def exterior (k : ℕ) (D : Matrix n n ℝ) : Matrix (Index n k) (Index n k) ℝ :=
  of fun S T => (D.submatrix (rows S) (rows T)).det

theorem exterior_transpose (D : Matrix n n ℝ) :
    (exterior k D)ᵀ = exterior k Dᵀ := by
  ext S T
  exact (det_transpose (D.submatrix (rows T) (rows S))).symm

theorem exterior_mul (D F : Matrix n n ℝ) :
    exterior k (D * F) = exterior k D * exterior k F := by
  ext S T
  let A := Dᵀ.submatrix id (rows S)
  let B := F.submatrix id (rows T)
  change (Aᵀ * B).det = _
  rw [gram, Matrix.mul_apply]
  exact sum_congr rfl fun J _ => congrArg (· * wedge B J)
    (det_transpose (D.submatrix (rows S) (rows J)))

theorem exterior_wedge (D : Matrix n n ℝ) (A : Matrix n (Fin k) ℝ) :
    wedge (D * A) = exterior k D *ᵥ wedge A := by
  ext S
  change ((Dᵀ.submatrix id (rows S))ᵀ * A).det = ∑ J, exterior k D S J * wedge A J
  rw [gram]
  exact sum_congr rfl fun J _ => congrArg (· * wedge A J)
    (det_transpose (D.submatrix (rows S) (rows J)))

end
end PolarHeat.Grassmann
