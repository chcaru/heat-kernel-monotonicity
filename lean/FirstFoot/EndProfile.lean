/-
All common minors have explicit limits, including those with a missing order.
-/
import FirstFoot.EndAdjusted

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {m : ℕ} {v : ℝ}

def profile (w : Orders m) := det (fun i j => pivot (consecutive m i) (w j))

theorem profile_expand (w : Orders (m+1)) :
    profile w = ∑ j, (-1:ℝ)^j.val * pivot m (w j) * profile (w ∘ j.succAbove) := by
  rw [profile,det,Matrix.det_succ_row_zero,cons_top]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,top_zero]
  congr 1

theorem profile_zero (w : Orders m) (j : Fin m) (hj : m ≤ w j) : profile w = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  change pivot (consecutive m i) (w j) = 0
  exact if_neg (by unfold consecutive; omega)

theorem profile_pos (m : ℕ) : 0 < profile (consecutive m) := by
  unfold profile det
  let d (i : Fin m) := ((consecutive m i).factorial:ℝ)
  have he : Matrix.of (fun i j => pivot (consecutive m i) (consecutive m j)) =
      Matrix.diagonal d := by
    ext i j
    rw [Matrix.of_apply,pivot,Matrix.diagonal_apply]
    by_cases h : i = j
    · subst j; simp [d]
    rw [if_neg h,if_neg (by unfold consecutive; omega)]
  rw [he,Matrix.det_diagonal]
  exact prod_pos fun i _ => by unfold d; positivity

theorem common_limit (σ : ℕ) (h : |v| < 1) (w : Orders m) :
    Tendsto (fun t => minorAt w (common m σ) t (v*t)) atTop (𝓝 (profile w)) := by
  induction m with
  | zero =>
    simp only [minorAt,profile,det,Matrix.det_isEmpty]
    exact tendsto_const_nhds
  | succ m ih =>
    simp only [common_expand,profile_expand]
    exact tendsto_finsetSum univ fun j _ =>
      (((pivots σ h m (w j)).limit).const_mul ((-1:ℝ)^j.val)).mul (ih (w ∘ j.succAbove))

end Terminal

end
end HeatKernel.FirstFoot
