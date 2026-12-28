/-
A rational certificate for each tilted ratio, with a running binomial coefficient.
-/
import ClassicalGroups.SmallLeader

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime.Finite
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}

open Ensemble (RatPoint)
open Ensemble.RatPoint

variable {B U C : RatPoint} {i y : ℕ}
def gap (n : ℕ) (B U : RatPoint) (i : ℕ) :=
  B * frac (i*(n-i)*(n+1)) (n*n) - U * (min i (n-i):ℕ)

theorem gap_eq (h : i < n) :
    (gap n B U i).value = exponent n B.value U.value i := by
  have hp : 0 < n := by omega
  rw [gap,value_sub,value_mul,value_mul,value_nat,value_frac (by positivity),exponent,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.le,Nat.cast_succ]
  ring

def under (x : RatPoint) := Ensemble.RatPoint.low (x*frac 1 4)^4

theorem under_le (x : RatPoint) (h : 0 ≤ x.value) : (under x).value ≤ exp x.value := by
  have hp : 0 ≤ (x*frac 1 4).value := by
    rw [value_mul,value_frac (by decide)]
    positivity
  rw [under,value_pow]
  refine (pow_le_pow_left₀ ?_ (low_le _ hp) 4).trans_eq ?_
  · rw [Ensemble.RatPoint.low,value_pow];positivity
  rw [← exp_nat_mul,value_mul,value_frac (by decide)]
  norm_num;ring

def checkRatio (n : ℕ) (B U : RatPoint) (i a y : ℕ) :=
  (fixed y).lt 1 &&
    (decide (i = 0) || ((0:RatPoint).le (gap n B U i) &&
      ((a:RatPoint)^2).le (fixed y * under (gap n B U i))))

theorem fixed_nn (y : ℕ) : 0 ≤ (fixed y).value := by
  rw [fixed,value_frac (by decide)]
  positivity

theorem checked (h : i < n) (hc : checkRatio n B U i (n.choose i) y = true) :
    q n B.value U.value i ≤ (fixed y).value ∧ (fixed y).value < 1 := by
  rw [checkRatio,Bool.and_eq_true,lt_true,value_lit,Nat.cast_one] at hc
  refine ⟨?_,hc.1⟩
  rw [q]
  split
  · exact fixed_nn _
  next hi =>
    have hh := hc.2
    simp only [hi,decide_false,Bool.false_or,Bool.and_eq_true,le_true,value_mul,
      value_pow,value_nat,show (0:RatPoint).value = 0 from by simp [value,den];rfl] at hh
    rw [← gap_eq h,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    exact hh.2.trans (mul_le_mul_of_nonneg_left (under_le _ hh.1) (fixed_nn _))
end
end HeatKernel.FirstFoot.LateTime.Finite
