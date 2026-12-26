/-
The limiting matrix has a free first row and ordinary derivatives at the two nearest integers.
-/
import FirstFoot.SliceDet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {d j : ℕ}

def formula (d j : ℕ) (s : ℝ) (z : ℕ → ℝ) (i : Fin (d+j+1)) (r : ℕ) :=
  let q := consecutive (d+j+1) i
  if i = 0 then z r else
    if q < d then pivot q r else gain (d+j) d s * fall r (q-d)

def limiting (d j : ℕ) (s : ℝ) (z : ℕ → ℝ) : Mat (d+j+1) :=
  Matrix.of fun i k => formula d j s z i (consecutive (d+j+1) k)

theorem test_entry (s : ℝ) (z : ℕ → ℝ) (i k : Fin (d+j+1)) :
    let q := consecutive (d+j+1) k
    testCols d j (limiting d j s z) i k =
      ladder (-1) (formula d j s z i) (q-d) (min q d) := by
  intro q
  have hq : q ≤ d+j := by unfold q consecutive; omega
  apply ladder_congr
  intro r hr
  have hr' : r ≤ d+j := by change r ≤ min q d + (q-d) at hr; omega
  rw [limiting,Matrix.of_apply,show consecutive (d+j+1) (atOrder (d+j) r) = r by
    unfold consecutive atOrder; simp; omega]

theorem table_limit (s : ℝ) {f : ℕ → ℝ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ k, Tendsto (f k) atTop (𝓝 (z k))) (i k : Fin (d+j+1)) :
    Tendsto (fun t => changeRows d j t
      (tableTop (d+j) (d+j) t (tilt d j s t*t) (fun a => f a t)) i k)
        atTop (𝓝 (limiting d j s z i k)) := by
  rw [limiting,Matrix.of_apply,formula]
  by_cases hi : i = 0
  · subst i
    simp only [changeRows,Matrix.of_apply,if_true,tableTop,first,Function.comp_apply]
    exact hz _
  have hq := order_lt hi
  simp only [changeRows_entry _ _ _ _ hi,if_neg hi,rightDer]
  by_cases hl : consecutive (d+j+1) i < d
  · rw [if_pos hl]
    simp only [if_pos hl,min_eq_left hl.le]
    exact zero_row _ _ _ _ _ _ hl
  rw [if_neg hl]
  simp only [if_neg hl,min_eq_right (le_of_not_gt hl)]
  exact one_row _ _ _ _ _ _ (by omega)

end SliceLimit

end
end HeatKernel.FirstFoot
