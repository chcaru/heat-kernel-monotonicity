/-
Unconditional strict decrease of the central value through the logarithmic matching point, starting at 5.55/n.
-/
import ClassicalGroups.WideBand

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem Wide.cost (h : Wide n t) : expense n t ≤ 28*fraction n t*C n t := by
  have ht := h.ht
  have hn : 0 < n := by have := h.dimension;omega
  have hc : 0 < C n t := pos_of_mul_pos_left
    (by simpa only [div_eq_mul_inv] using (show 0 < C n t/(n:ℝ)^2 by linarith [h.payment]))
    (inv_nonneg.mpr (sq_nonneg (n:ℝ)))
  have hr := translated (n:=n+1) (by omega) ht (by rw [Nat.cast_succ];linarith [h.2])
  have h1 : 0 < n-1 := by have := h.dimension;omega
  have hl : 1+0 ≤ opposite (n-1) t := by linarith [opposite_ge h1 ht,(fraction_lt h1 ht).1]
  have hb : bump n t/(n:ℝ)^2 ≤ 0.266 := by
    apply (bump_bound h.1.1 ht le_rfl hl hr).trans
    exact sub_le_self _ (by positivity)
  have he := expense_upper hn ht (by norm_num) (by norm_num) h.payment le_rfl hb
  linarith only [he,mul_pos (fraction_pos hn ht) hc]

theorem final_constant {b : ℝ} (hb : 13.5 ≤ b) :
    9*28*0.52*exp (b/4)*exp (-0.568*b) < 2 := by
  have hh := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 4.25 by norm_num) 11
  norm_num [sum_range_succ,Nat.factorial] at hh
  rw [mul_assoc,← exp_add,show b/4+ -0.568*b = -(0.318*b) by ring,
    exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith only [hh,exp_le_exp.mpr (show 4.25 ≤ 0.318*b by linarith)]

theorem Wide.negative (h : Wide n t) (b : Fin n) : deriv (ShortTime.F b) t < 0 := by
  have hn := Fin.pos b
  have ht := h.ht
  have hc : 0 < C n t := pos_of_mul_pos_left
    (by simpa only [div_eq_mul_inv] using (show 0 < C n t/(n:ℝ)^2 by linarith [h.payment]))
    (inv_nonneg.mpr (sq_nonneg (n:ℝ)))
  apply signal_test (by have := h.dimension;omega) b ht h.2
  have hh := mul_lt_mul_of_pos_right (final_constant h.2) (show 0 < n*t*C n t by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left h.cost (exp_pos (n*t/4)).le,
    mul_le_mul_of_nonneg_left h.decay (show 0 ≤ exp (n*t/4)*C n t by positivity)]

theorem through_log (hn : 49 ≤ n) (b : Fin n)
    (hl : 5.55 ≤ n*t) (hu : n*t ≤ log n + 9/2) :
    deriv (ShortTime.F b) t < 0 := by
  rcases le_total (n*t) 13.5 with he|he
  · exact seven_band b ⟨hn,hu⟩ hl he
  exact Wide.negative ⟨⟨hn,hu⟩,he⟩ b
end
end HeatKernel.FirstFoot.Ensemble
