/-
Expansion of the first column identifies the finite moment functional.
-/
import FirstFoot.SlopeSine

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {y : ℝ}

def extra (m : ℕ) (y : ℝ) (k : ℕ) : DualHeat.Sites (m+1) :=
  ⟨Fin.cons y (fun _ => 0), Fin.cons k (consecutive m)⟩

def columnWeight (m i : ℕ) : ℂ :=
  if hi : i < m+1 then
    (-1:ℂ)^i *
      ((leading (extra m 0 0)).submatrix (Fin.succAbove (⟨i,hi⟩ : Fin (m+1))) Fin.succ).det
  else 0

theorem determinant_moment (m : ℕ) (y : ℝ) (k : ℕ) :
    (leading (extra m y k)).det = momentAt m (m+1) (columnWeight m) y k := by
  rw [Matrix.det_succ_column_zero,momentAt,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  have he : (leading (extra m y k)).submatrix i.succAbove Fin.succ =
      (leading (extra m 0 0)).submatrix i.succAbove Fin.succ := by
    ext a b
    simp only [Matrix.submatrix_apply,leading,Matrix.of_apply,extra,Fin.cons_succ]
  rw [he,columnWeight,dif_pos i.isLt]
  have h0 : leading (extra m y k) i 0 = character m k y 0 i.val := by
    simp [leading,extra]
  rw [h0]
  ring

theorem cofactor_vanish (m : ℕ) : Vanish m (m+1) (columnWeight m) 0 m := by
  intro k hk
  rw [← determinant_moment]
  let j : Fin m := ⟨m-1-k,by omega⟩
  have hj : consecutive m j = k := by simp only [consecutive,j]; omega
  apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j)
  intro i
  simp only [leading,Matrix.of_apply,extra,Fin.cons_succ,Fin.cons_zero,hj]

theorem leading_ratio (m : ℕ) (hy : 0 < y) (hu : y < 1) :
    (leading (extra m y 1)).det = (offset m y:ℂ)*(leading (sites m y 1)).det := by
  change _ = _ * (leading (extra m y 0)).det
  rw [determinant_moment,determinant_moment,first_ratio (cofactor_vanish m) hy hu]

end SlopeLimit

end
end HeatKernel.FirstFoot
