/-
Replacing all common columns by their adjusted versions preserves every maximal minor.
-/
import FirstFoot.SliceRows
import FirstFoot.EndAdjusted
import FirstFoot.SharpBorder

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def adjustedTable {m : ℕ} (w : Orders m) (σ : ℕ) (t x : ℝ) : Mat m :=
  Matrix.of fun i k => adjusted σ t x (consecutive m i) (w k)

theorem adjusted_det {m : ℕ} (w : Orders m) (σ : ℕ) (t x : ℝ) :
    (adjustedTable w σ t x).det = minorAt w (common m σ) t x := by
  induction m with
  | zero => simp [minorAt,det,Matrix.det_isEmpty]
  | succ m ih =>
    rw [common_expand,Matrix.det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [← ih]
    have he : (adjustedTable w σ t x).submatrix Fin.succ j.succAbove =
        adjustedTable (w ∘ j.succAbove) σ t x := by
      ext i k
      simp only [adjustedTable,Matrix.submatrix_apply,Matrix.of_apply,Function.comp_apply]
      rw [show consecutive (m+1) i.succ = consecutive m i by unfold consecutive; simp; omega]
    rw [he]
    rfl

def tableTop (m σ : ℕ) (t x : ℝ) (z : ℕ → ℝ) : Mat (m+1) :=
  Matrix.of (head (z ∘ consecutive (m+1))
    (fun i k => adjusted σ t x (consecutive m i) (consecutive (m+1) k)))

theorem adjusted_border (m : ℕ) (t v : ℝ) (z : ℕ → ℝ → ℝ) :
    (tableTop m m t (v*t) (fun k => z k t)).det = Sharp.border m v z t := by
  rw [Matrix.det_succ_row_zero,Sharp.border]
  refine sum_congr rfl fun j _ => ?_
  rw [← adjusted_det]
  rfl

end SliceLimit

end
end HeatKernel.FirstFoot
