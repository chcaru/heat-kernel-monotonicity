/-
The sign classes of the sine projection are ordered even across the missing constant term.
-/
import FirstFoot.RayProjection

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

def angle (t : ℝ) (i : ℤ) := (i:ℝ)*t + if i < 0 then π else 0
def grade (t u : ℝ) (i : ℤ) := rank (angle t i-u)

theorem rank_lower {v : ℝ} (hv : 0 < v) : 0 ≤ rank v := by
  rw [← rank_zero le_rfl pi_pos]
  exact rank_mono hv.le

theorem rank_upper {v : ℝ} (hv : v < π) : rank v ≤ 0 := by
  by_contra! he
  have hl := (edge_mono.monotone (show 1 ≤ rank v by omega)).trans (enclosure v).1
  simp [edge] at hl
  exact hv.not_ge hl

variable {i j : ℤ} {t u : ℝ}

theorem graded (hu : |u| < t) (_hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≤ j) :
    grade t u i ≤ grade t u j := by
  have ht := (abs_nonneg u).trans_lt hu
  have h := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ j by exact_mod_cast hij) ht.le
  unfold grade angle
  by_cases ha : i < 0
  · rw [if_pos ha]
    by_cases hb : j < 0
    · rw [if_pos hb]
      exact rank_mono (by linarith)
    rw [if_neg hb]
    have h1 : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    have h2 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    exact (rank_upper (by linarith only [mul_le_mul_of_nonneg_right h1 ht.le,(abs_lt.mp hu).1])).trans
      (rank_lower (by linarith only [mul_le_mul_of_nonneg_right h2 ht.le,(abs_lt.mp hu).2]))
  rw [if_neg ha,if_neg (show ¬j < 0 by omega)]
  exact rank_mono (by linarith)

def aligned (c : ℤ → ℝ) (i : ℤ) := (i < 0 → c i ≤ 0) ∧ (0 < i → 0 ≤ c i)

theorem projected {c : ℤ → ℝ} (hc : aligned c i) (hi : i ≠ 0) (t u : ℝ) :
    0 ≤ parity (grade t u i) * (c i*sin (i*t-u)) := by
  have he := sign_rank (angle t i-u)
  rcases lt_or_gt_of_ne hi with h|h
  · rw [angle,if_pos h,add_sub_right_comm,sin_add_pi] at he
    rw [grade]
    have hp := mul_nonneg (neg_nonneg.mpr (hc.1 h)) he
    rw [angle,if_pos h,add_sub_right_comm]
    linarith only [hp]
  rw [angle,if_neg h.not_gt,add_zero] at he
  rw [grade,angle,if_neg h.not_gt,add_zero,mul_left_comm]
  exact mul_nonneg (hc.2 h) he


end RayCount

end
end HeatKernel.FirstFoot
