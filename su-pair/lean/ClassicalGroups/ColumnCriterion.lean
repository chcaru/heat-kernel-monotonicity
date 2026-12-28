/-
A certificate for all later times in a fixed degree.
-/
import ClassicalGroups.ColumnProduct

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

variable {B U C : RatPoint} {i y : ℕ}
def accepts (n : ℕ) (B U C : RatPoint) (l : List ℕ) :=
  decide (5 ≤ n) && (1:RatPoint).le B && B.le 14 && (1:RatPoint).le U &&
  (0:RatPoint).le C && checkAll n B U l 0 1 &&
  (mark n:RatPoint).lt (C * (n:RatPoint)^2 * Ensemble.RatPoint.high B *
    under (U*(mark n:RatPoint)) * remaining l)

theorem valid {l : List ℕ} (h : accepts n B U C l = true) :
    Sufficient n B.value U.value C.value := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,le_true,lt_true,value_mul,
    value_nat,value_pow,value_lit 1,value_lit 14,Nat.cast_one,show (0:RatPoint).value = 0 by simp [value,den];rfl] at h
  obtain ⟨⟨⟨⟨⟨⟨hn,hb⟩,hb'⟩,hu⟩,hc⟩,he⟩,hg⟩ := h
  obtain ⟨hs,hr,hh⟩ := bound he
  refine ⟨hn,hb,hu,hs,hg.trans_le ?_⟩
  have hb1 := high_le B (by norm_num at hb';exact hb')
  have hu1 := under_le (U*(mark n:RatPoint)) (by
    rw [value_mul,value_nat];exact mul_nonneg (by linarith) (by positivity))
  rw [value_mul,value_nat] at hu1
  have he1 : 0 ≤ (Ensemble.RatPoint.high B).value := by
    rw [Ensemble.RatPoint.high,value_mul,value_pow,Ensemble.RatPoint.low,value_pow]
    positivity
  have he2 : 0 ≤ (under (U*(mark n:RatPoint))).value := by rw [under,value_pow];positivity
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hu1 he2
    (by positivity)) hh hr (by positivity)

theorem after (hn : 14 ≤ n) {l : List ℕ} (h : accepts n B U (fixed 800000) l = true)
    (j : Fin n) (ht : B.value ≤ n*t) : deriv (ShortTime.F j) t < 0 := by
  apply decreasing (valid h) j ht _ (fixed_nn _)
  rw [fixed,value_frac (by decide)]
  convert normal hn using 2
  norm_num
end
end HeatKernel.FirstFoot.LateTime.Finite
