/-
Summation by parts gives a triangular system for both sets of vanishing moments.
-/
import FirstFoot.DualDifference

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n d m r : ℕ} {y : ℝ} {x : ℕ → ℂ}

theorem vanishing_sum (h : Vanish n (d+1) x 0 (m+1)) : partialSum x d = 0 := by
  simpa [partialSum,momentAt,character] using h 0 (Nat.succ_pos _)

theorem reduce (n : ℕ) (h : partialSum x d = 0) (y : ℝ) (k : ℕ) :
    momentAt n (d+1) x y k = (1-rotor y)*momentAt n d (partialSum x) y k -
      rotor y * ∑ j ∈ range k, diagonal k j * momentAt n d (partialSum x) y j := by
  have ha := abel (fun i => character n k y 0 i) x d
  rw [h,mul_zero,zero_add] at ha
  unfold momentAt
  rw [ha]
  simp only [mul_sum]
  rw [sum_comm (s := range k),← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [character_next]
  simp only [← mul_assoc,← sum_mul]
  simp only [mul_assoc (rotor y),← mul_sum]
  ring

theorem prefix_origin (h : Vanish n (d+1) x 0 (m+1)) :
    Vanish n d (partialSum x) 0 m := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have he := h (k+1) (by omega)
    rw [reduce n (vanishing_sum h),show rotor 0 = 1 by simp [rotor],sub_self,zero_mul,
      one_mul,zero_sub,neg_eq_zero,sum_range_succ] at he
    rw [sum_eq_zero (fun j hj => by rw [ih j (mem_range.mp hj) ((mem_range.mp hj).trans hk),
      mul_zero]),zero_add] at he
    apply (mul_eq_zero.mp he).resolve_left
    rw [diagonal,Nat.choose_succ_self_right,Nat.add_sub_cancel_left,pow_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) jump_ne

theorem prefix_other (hs : partialSum x d = 0) (hr : rotor y ≠ 1)
    (h : Vanish n (d+1) x y r) : Vanish n d (partialSum x) y r := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have he := h k hk
    rw [reduce n hs,sum_eq_zero (fun j hj => by
      rw [ih j (mem_range.mp hj) ((mem_range.mp hj).trans hk),mul_zero]),mul_zero,sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hr.symm)

end DualHeat

end
end HeatKernel.FirstFoot
