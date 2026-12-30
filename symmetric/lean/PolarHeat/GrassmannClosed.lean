/-
The rotation group is a closed set of matrices.
-/
import PolarHeat.GrassmannSO

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

theorem rotation_closed (n : Type) [Fintype n] [DecidableEq n] :
    IsClosed (↑(specialOrthogonalGroup n ℝ) : Set (Matrix n n ℝ)) := by
  have hc : Continuous (fun A : Matrix n n ℝ => A) := continuous_id
  have he : (↑(specialOrthogonalGroup n ℝ) : Set (Matrix n n ℝ)) =
      {A | A * Aᵀ = 1} ∩ {A | A.det = 1} :=
    Set.ext fun A => mem_specialOrthogonalGroup_iff.trans
      (and_congr_left' (mem_orthogonalGroup_iff _ _))
  rw [he]
  exact (isClosed_eq (hc.matrix_mul hc.matrix_transpose) continuous_const).inter
    (isClosed_eq hc.matrix_det continuous_const)

end
end PolarHeat.Grassmann
