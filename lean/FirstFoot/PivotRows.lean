/-
Read the diagonal of the transformed common rows.
-/
import FirstFoot.PivotOrder

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {m d j a b : ℕ} {t : ℝ}

theorem basis_prod (d j : ℕ) (t : ℝ) :
    (basis d j t).det = ∏ i, basis d j t i i := by
  rw [← Matrix.det_submatrix_equiv_self (perm d j)]
  refine (Matrix.det_of_lowerTriangular _ ?_).trans
    (Equiv.prod_comp (perm d j) (fun i => basis d j t i i))
  intro i k h
  change i < k at h
  apply off_band
  change reorder _ _ (reorder d j i) < reorder _ _ (reorder d j k)
  rwa [reorder_inv d j i,reorder_inv d j k]

theorem basis_diag (d j : ℕ) (ht : 0 < t) (i : Fin (d+j)) :
    basis d j t i.succ i.succ = if i.val < j then ((2*t)^j)⁻¹ else 1 := by
  simp only [basis,changeRows,Matrix.of_apply,if_neg (Fin.succ_ne_zero i),rightDer]
  by_cases hi : i.val < j
  · have hq : d ≤ consecutive (d+j+1) i.succ := by unfold consecutive; simp; omega
    rw [if_neg (not_lt.mpr hq),min_eq_right hq,if_pos hi,ladder_last]
    · rw [Matrix.one_apply,if_pos,one_div]
      simp only [Fin.ext_iff,atOrder,consecutive,Fin.val_succ]
      omega
    intro r _ hr
    rw [Matrix.one_apply,if_neg]
    simp only [Fin.ext_iff,atOrder,Fin.val_succ]
    simp only [consecutive,Fin.val_succ] at hr
    omega
  have hq : consecutive (d+j+1) i.succ < d := by unfold consecutive; simp; omega
  rw [if_pos hq,min_eq_left hq.le,if_neg hi,ladder_first]
  · rw [Matrix.one_apply,if_pos,mul_one,div_self (by positivity)]
    simp only [Fin.ext_iff,atOrder,consecutive,Fin.val_succ]
    omega
  intro r hr _
  rw [Matrix.one_apply,if_neg]
  simp only [Fin.ext_iff,atOrder,Fin.val_succ]
  simp only [consecutive,Fin.val_succ] at hr
  omega

end SliceLimit

end
end HeatKernel.FirstFoot
