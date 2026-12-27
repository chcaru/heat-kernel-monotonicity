/-
Changing the common rows is left multiplication by one matrix shared by every turn and tilt.
-/
import FirstFoot.SliceCommon

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

def atOrder (m r : ℕ) : Fin (m+1) := ⟨m-r,by omega⟩

def rightDer (d j q : ℕ) := if q < d then j else q-d

def changeRows (d j : ℕ) (t : ℝ) (A : Mat (d+j+1)) : Mat (d+j+1) :=
  Matrix.of fun i k => if i = 0 then A 0 k else
    let q := consecutive (d+j+1) i
    ladder (2*t) (fun r => A (atOrder (d+j) r) k)
      (rightDer d j q) (min q d) / (2*t)^j

theorem ladder_dot {m : ℕ} (A B : Mat (m+1)) (k : Fin (m+1)) (a b : ℕ) (c : ℝ) :
    ∑ i, ladder c (fun r => A (atOrder m r) i) b a * B i k =
      ladder c (fun r => (A*B) (atOrder m r) k) b a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    simp only [ladder,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [ih,ih]

theorem changeRows_mul (d j : ℕ) (t : ℝ) (A B : Mat (d+j+1)) :
    changeRows d j t (A*B) = changeRows d j t A * B := by
  ext i k
  by_cases hi : i = 0
  · subst i; simp [changeRows,Matrix.mul_apply]
  rw [Matrix.mul_apply]
  simp only [changeRows,Matrix.of_apply,if_neg hi,div_mul_eq_mul_div,← sum_div,ladder_dot]

def basis (d j : ℕ) (t : ℝ) := changeRows d j t 1

theorem changeRows_det (d j : ℕ) (t : ℝ) (A : Mat (d+j+1)) :
    (changeRows d j t A).det = (basis d j t).det * A.det := by
  rw [basis,← Matrix.det_mul,← changeRows_mul,one_mul]

end SliceLimit

end
end HeatKernel.FirstFoot
