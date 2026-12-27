/-
A fixed difference matrix transforms monomials above degree d into powers of x−1 times x^d.
-/
import FirstFoot.SliceEntries

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

def testCols (d j : ℕ) (A : Mat (d+j+1)) : Mat (d+j+1) :=
  Matrix.of fun i k =>
    let q := consecutive (d+j+1) k
    ladder (-1) (fun r => A i (atOrder (d+j) r)) (q-d) (min q d)

theorem dot_ladder {m : ℕ} (A B : Mat (m+1)) (i : Fin (m+1)) (a b : ℕ) (c : ℝ) :
    ∑ k, A i k * ladder c (fun r => B k (atOrder m r)) b a =
      ladder c (fun r => (A*B) i (atOrder m r)) b a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    simp only [ladder,mul_add,mul_left_comm (A _ _) c,sum_add_distrib,← mul_sum]
    rw [ih,ih]

theorem testCols_mul (d j : ℕ) (A B : Mat (d+j+1)) :
    testCols d j (A*B) = A * testCols d j B := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [testCols,Matrix.of_apply,dot_ladder]

def commonFactor (d j : ℕ) (t : ℝ) :=
  (basis d j t).det * (testCols d j 1).det

theorem changed_det (d j : ℕ) (t : ℝ) (A : Mat (d+j+1)) :
    (testCols d j (changeRows d j t A)).det = commonFactor d j t * A.det := by
  have he := testCols_mul d j (changeRows d j t A) 1
  rw [Matrix.mul_one] at he
  rw [he,Matrix.det_mul,changeRows_det,commonFactor]
  ring

end SliceLimit

end
end HeatKernel.FirstFoot
