/-
The limiting determinant is triangular in the basis 1, x, …, x^d, x^d(x−1), … .
-/
import FirstFoot.SliceTriangular

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {d j : ℕ}

theorem triangular (d j : ℕ) (s : ℝ) (z : ℕ → ℝ) :
    (testCols d j (limiting d j s z)).BlockTriangular id := by
  intro i k hk
  change k < i at hk
  have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hk)
  have he : consecutive (d+j+1) i < consecutive (d+j+1) k := by unfold consecutive; omega
  rw [test_entry]
  unfold formula
  by_cases hl : consecutive (d+j+1) i < d
  · simp only [if_neg hi,if_pos hl]
    apply null_ladder
    intro u hu
    exact if_neg (by omega)
  simp only [if_neg hi,if_neg hl]
  exact fall_zero _ _ _ _ (by omega)

def diagonal (d j : ℕ) (s : ℝ) (q : ℕ) : ℝ :=
  if q < d then q.factorial else gain (d+j) d s * (q-d).factorial

theorem diag_eq (s : ℝ) (z : ℕ → ℝ) {i : Fin (d+j+1)} (hi : i ≠ 0) :
    testCols d j (limiting d j s z) i i = diagonal d j s (consecutive (d+j+1) i) := by
  rw [test_entry]
  unfold formula
  by_cases hl : consecutive (d+j+1) i < d
  · simp only [diagonal,if_neg hi,if_pos hl,Nat.sub_eq_zero_of_le hl.le,
      min_eq_left hl.le,ladder,pivot,if_true]
  simp only [diagonal,if_neg hi,if_neg hl]
  exact fall_diag _ _ _

theorem top_eq (d j : ℕ) (s : ℝ) (z : ℕ → ℝ) :
    testCols d j (limiting d j s z) 0 0 = ladder (-1) z j d := by
  rw [test_entry]
  have he : consecutive (d+j+1) 0 = d+j := rfl
  unfold formula
  simp only [he,Nat.add_sub_cancel_left,min_eq_right (Nat.le_add_right d j),if_true]

end SliceLimit

end
end HeatKernel.FirstFoot
