/-
Rational upper bound on the charge and lower bound on both removed columns.
-/
import ClassicalGroups.ReducedComparison

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

variable {B U C : RatPoint}
def minPay (n i : ℕ) (B U : RatPoint) :=
  (n.choose i : RatPoint)^2 * Ensemble.RatPoint.high (gap n B U i)

theorem minPay_le {i : Fin n} (hi : hgt i = 1) (h : (gap n B U i.val).value ≤ 14) :
    (minPay n i.val B U).value ≤ q n B.value U.value i.val := by
  have hn : i.val ≠ 0 := by unfold hgt at hi;omega
  rw [minPay,value_mul,value_pow,value_nat,q,if_neg hn,← gap_eq i.isLt]
  exact mul_le_mul_of_nonneg_left (high_le _ h) (by positivity)

def trimTest (n i j : ℕ) (B U C : RatPoint) (l : List ℕ) :=
  decide (5 ≤ n) && (1:RatPoint).le B && B.le 14 && (1:RatPoint).le U &&
  (0:RatPoint).le C && checkAll n B U l 0 1 &&
  (gap n B U i).le 14 && (gap n B U j).le 14 &&
  (mark n:RatPoint).lt ((C * (n:RatPoint)^2 * Ensemble.RatPoint.high B *
    under (U*(mark n:RatPoint)) + (mark n:RatPoint) *
    (1+minPay n i B U+minPay n j B U)) * remaining l)

theorem valid_trim {i j : Fin n} {l : List ℕ} (hi : hgt i = 1) (hj : hgt j = 1)
    (hne : i ≠ j) (h : trimTest n i.val j.val B U C l = true) :
    Reduced n B.value U.value C.value i j := by
  simp only [trimTest,value_add,Bool.and_eq_true,decide_eq_true_eq,le_true,lt_true,value_mul,
    value_nat,value_pow,value_lit 1,value_lit 14,Nat.cast_one,show (0:RatPoint).value = 0 by simp [value,den];rfl] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn,hb⟩,hb'⟩,hu⟩,hc⟩,he⟩,ha⟩,hz⟩,hg⟩ := h
  obtain ⟨hs,hr,hh⟩ := bound he
  refine ⟨hn,hb,hu,hs,hne,hi,hj,hg.trans_le ?_⟩
  have hb1 := high_le B (by norm_num at hb';exact hb')
  have hu1 := under_le (U*(mark n:RatPoint)) (by
    rw [value_mul,value_nat];exact mul_nonneg (by linarith) (by positivity))
  rw [value_mul,value_nat] at hu1
  have he1 : 0 ≤ (Ensemble.RatPoint.high B).value := by
    rw [Ensemble.RatPoint.high,value_mul,value_pow,Ensemble.RatPoint.low,value_pow]
    positivity
  have he2 : 0 ≤ (under (U*(mark n:RatPoint))).value := by rw [under,value_pow];positivity
  refine mul_le_mul (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hu1 he2
    (by positivity)) (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (minPay_le hi (by norm_num at ha;exact ha)))
    (minPay_le hj (by norm_num at hz;exact hz))) (by positivity))) hh hr ?_
  have hq := q_nn n B.value U.value i.val
  have hp := q_nn n B.value U.value j.val
  positivity
end
end HeatKernel.FirstFoot.LateTime.Finite
