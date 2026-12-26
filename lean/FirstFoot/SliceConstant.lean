/-
The common nonzero constant in the limiting determinant and its exact dependence on the tilt.
-/
import FirstFoot.SliceDiagonal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

def constant (d j : ℕ) :=
  ∏ i : Fin (d+j), diagonal d j 0 (consecutive (d+j+1) i.succ)

theorem constant_ne (d j : ℕ) : constant d j ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [diagonal]
  split
  · positivity
  unfold gain wave
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_pos _).ne'
    (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num))) (by positivity)

theorem count_sign (d j : ℕ) (s : ℝ) :
    (∏ i : Fin (d+j), if (i:ℕ) < j then exp s else (1:ℝ)) = exp (j*s) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < j then exp s else (1:ℝ)),prod_ite,
    show {i ∈ range (d+j) | i < j} = range j by ext; simp; omega]
  simp [exp_nat_mul]

theorem leading_det (d j : ℕ) (s : ℝ) (z : ℕ → ℝ) :
    (testCols d j (limiting d j s z)).det = constant d j * ladder (-1) z j d * exp (j*s) := by
  rw [Matrix.det_of_upperTriangular (triangular d j s z),Fin.prod_univ_succ,top_eq,
    ← count_sign d j s,constant,mul_comm _ (ladder (-1) z j d),mul_assoc,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [diag_eq s z (Fin.succ_ne_zero i)]
  by_cases hi : i.val < j
  · have hh : ¬ consecutive (d+j+1) i.succ < d := by unfold consecutive; simp; omega
    simp only [diagonal,if_neg hh,if_pos hi,gain,exp_zero]
    ring
  have hh : consecutive (d+j+1) i.succ < d := by unfold consecutive; simp; omega
  simp only [diagonal,if_pos hh,if_neg hi,mul_one]

end SliceLimit

end
end HeatKernel.FirstFoot
