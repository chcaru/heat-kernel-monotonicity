/-
Compactness of the special unitary group in the ambient operator norm.
-/
import FirstFoot.GeometricCriterion

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem su_compact (hn : 0 < n) : CompactSpace (SU n) := by
  have hc : IsCompact (unitary (Mat n) : Set (Mat n)) :=
    isCompact_iff_compactSpace.mpr (unitary_compact hn)
  have hd : Continuous (fun M : Mat n => M.det) := continuous_id.matrix_det
  apply isCompact_iff_compactSpace.mp
  have he : (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Mat n)) =
      (unitary (Mat n) : Set (Mat n)) ∩ {M | M.det = 1} := by
    ext M
    exact Matrix.mem_specialUnitaryGroup_iff
  rw [he]
  exact hc.inter_right (isClosed_eq hd continuous_const)

end
end HeatKernel.FirstFoot.MatrixHeat
