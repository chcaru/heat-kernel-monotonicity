/-
Scaled-time threshold and the elementary exponential constants for the outer tail.
-/
import ClassicalGroups.ColumnEntropy

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def cutoff (n : ℕ) := log n + 9/2

theorem log_fortynine : log 49 ∈ Set.Icc (3.88:ℝ) 4 := by
  have hh : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul];norm_num
  constructor
  · apply (le_log_iff_exp_le (by norm_num)).mpr
    rw [show (3.88:ℝ) = 4-0.12 by norm_num,exp_sub,div_le_iff₀ (exp_pos _),hh]
    linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 4,add_one_le_exp 0.12]
  apply (log_le_iff_le_exp (by norm_num)).mpr
  rw [hh]
  linarith [pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4]

theorem cutoff_bounds (hn : 49 ≤ n) :
    8.38 ≤ cutoff n ∧ 5*cutoff n ≤ n := by
  have hi : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  rw [cutoff]
  constructor
  · linarith only [log_fortynine.1,log_le_log (by norm_num) hi]
  linarith only [log_fortynine.2,hi,tangent_log (by norm_num : (0:ℝ) < 49) hp]

theorem tall_bounds (hn : 49 ≤ n) (k : Fin n) (hk : ¬thin (cutoff n) k) :
    6 ≤ hgt k ∧ (hgt k:ℝ)/n ∈ Set.Icc (1/cutoff n) (1/2) := by
  have hh : (n:ℝ) < cutoff n * hgt k := lt_of_not_ge hk
  obtain ⟨ha,hb⟩ := cutoff_bounds hn
  have hu : 0 < cutoff n := by linarith
  have hp := Fin.pos k
  have he : (5:ℝ) < hgt k := by
    apply lt_of_mul_lt_mul_left _ hu.le;linarith
  refine ⟨by exact_mod_cast he,?_⟩
  rw [Set.mem_Icc,div_le_div_iff₀ hu (by positivity),div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (2:ℝ)*hgt k ≤ n := by exact_mod_cast (show 2*hgt k ≤ n by unfold hgt;omega)
  constructor <;> linarith

theorem discount : exp (-0.2) ≤ 0.82 := by
  have h := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.2 by norm_num) 4
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  norm_num;linarith
end
end HeatKernel.FirstFoot.LateTime
