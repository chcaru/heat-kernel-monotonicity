/-
Strict decrease for nt at least pi squared in the remaining degrees.
-/
import ClassicalGroups.FewChecks

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

theorem leader_five (hn : 5 ≤ n) :
    (fixed 280000).value*(n:ℝ) ≤ first n * cos (2*π/n) := by
  have hi : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hf : 0.96*n ≤ first n := by
    rw [first,le_div_iff₀ hp];nlinarith
  have ha : 0.30 ≤ cos (2*π/n) := by
    refine le_trans (b := cos (2*(π/5))) ?_
      (cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) ?_)
    · rw [cos_two_mul,cos_pi_div_five]
      have hh : 2.23 ≤ √5 := by rw [le_sqrt (by norm_num) (by norm_num)];norm_num
      nlinarith
    rw [div_le_iff₀ hp];nlinarith [pi_pos]
  rw [fixed,value_frac (by decide)]
  exact le_trans (by norm_num;linarith) (mul_le_mul hf ha (by norm_num) (first_pos (by omega)).le)

theorem leader_eight (hn : 8 ≤ n) :
    (fixed 600000).value*(n:ℝ) ≤ first n * cos (2*π/n) := by
  have hi : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hf : 0.98*n ≤ first n := by
    rw [first,le_div_iff₀ hp];nlinarith
  have ha : 0.68 ≤ cos (2*π/n) := by
    have h : 2*π/n ≤ 0.80 := by rw [div_le_iff₀ hp];linarith [pi_lt_d2]
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [show (0:ℝ) ≤ 2*π/n by positivity]
  rw [fixed,value_frac (by decide)]
  exact le_trans (by norm_num;linarith) (mul_le_mul hf ha (by norm_num) (first_pos (by omega)).le)

theorem few_late (hn : 5 ≤ n) (hu : n ≤ 13) (k : Fin n) (ht : π^2 ≤ n*t) :
    deriv (ShortTime.F k) t < 0 := by
  have he : (fixed 9860000).value ≤ n*t := by
    rw [fixed,value_frac (by decide)]
    norm_num
    nlinarith [pi_gt_d4]
  interval_cases n
  · exact late_reduced (valid_trim (i:=⟨1,by decide⟩) (j:=⟨4,by decide⟩)
      (by decide) (by decide) (by decide) few5) k he (leader_five hn) (fixed_nn _)
  · exact late_reduced (valid_trim (i:=⟨1,by decide⟩) (j:=⟨5,by decide⟩)
      (by decide) (by decide) (by decide) few6) k he (leader_five hn) (fixed_nn _)
  · exact late_reduced (valid_trim (i:=⟨1,by decide⟩) (j:=⟨6,by decide⟩)
      (by decide) (by decide) (by decide) few7) k he (leader_five hn) (fixed_nn _)
  · exact decreasing (valid few8) k he (leader_eight (by decide)) (fixed_nn _)
  · exact decreasing (valid few9) k he (leader_eight (by decide)) (fixed_nn _)
  · exact decreasing (valid few10) k he (leader_eight (by decide)) (fixed_nn _)
  · exact decreasing (valid few11) k he (leader_eight (by decide)) (fixed_nn _)
  · exact decreasing (valid few12) k he (leader_eight (by decide)) (fixed_nn _)
  · exact decreasing (valid few13) k he (leader_eight (by decide)) (fixed_nn _)
end
end HeatKernel.FirstFoot.LateTime.Finite
