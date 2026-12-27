/-
The polynomial basis used for the confluent determinant has determinant one.
-/
import FirstFoot.PivotSpan

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

theorem testCols_lower (d j : ℕ) :
    (testCols d j 1).BlockTriangular OrderDual.toDual := by
  intro i k h
  change i < k at h
  simp only [testCols,Matrix.of_apply]
  apply ladder_support
  intro r _ hr
  rw [Matrix.one_apply,if_neg]
  unfold consecutive at hr
  simp only [Fin.ext_iff,atOrder]
  omega

theorem testCols_one (d j : ℕ) (i : Fin (d+j+1)) : testCols d j 1 i i = 1 := by
  simp only [testCols,Matrix.of_apply]
  rw [ladder_last]
  · rw [Matrix.one_apply,if_pos]
    unfold consecutive
    simp only [Fin.ext_iff,atOrder]
    omega
  intro r _ hr
  rw [Matrix.one_apply,if_neg]
  unfold consecutive at hr
  simp only [Fin.ext_iff,atOrder]
  omega

theorem testCols_det (d j : ℕ) : (testCols d j 1).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (testCols_lower d j)]
  simp only [testCols_one,prod_const_one]

end SliceLimit

end
end HeatKernel.FirstFoot
