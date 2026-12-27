/-
The positive tilted exponent law including the removed monomial.
-/
import FirstFoot.ArrayLaw
import FirstFoot.Condition

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

open Circle

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem logistic (x : ℝ) : (1-h 1 x)/2 = 1/(1+exp x) := by
  have hd := at_one.denom x
  unfold h k
  field_simp
  rw [cosh_eq,sinh_eq,exp_neg]
  field_simp
  ring

theorem tilt_pos {j : ℤ} (hj : 0 < j) :
    tiltTerm X c j = exp (c-X j)/(1+exp (c-X j)) := by
  rw [tiltTerm,if_neg hj.not_ge,sub_zero,logistic,← neg_sub (X j) c,exp_neg]
  field_simp
  ring

theorem tilt_neg {j : ℤ} (hj : j ≤ 0) :
    tiltTerm X c j = -(exp (X j-c)/(1+exp (X j-c))) := by
  rw [tiltTerm,if_pos hj,logistic]
  field_simp
  ring

namespace OrderedLift

variable (hr : OrderedLift n T X) (ht : 0 < T)

def tilt (c : ℝ) : IntegerLaw := (hr.bits ht c).shift 1

theorem tilt_sum (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) : Summable (tiltTerm X c) := by
  refine Summable.of_norm_bounded (hr.summable_odds ht c) fun i => ?_
  rw [Real.norm_eq_abs,odds]
  split
  next hi =>
    rw [tilt_neg hi,abs_neg,abs_of_pos (by positivity)]
    exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)
  next hi =>
    rw [tilt_pos (lt_of_not_ge hi),abs_of_pos (by positivity)]
    exact div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)

theorem bits_mean (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) :
    HasSum (tiltTerm X c) (hr.bits ht c).mean := by
  have hs := (hr.tilt_sum ht c).hasSum
  have h := ((active_bern (hr.right_sum ht c)).plus (active_bern (hr.left_sum ht c)).flip).mean
  have he : (hr.bits ht c).mean = ∑' j, tiltTerm X c j := by
    refine tendsto_nhds_unique h ((paired_series hs).tendsto_sum_nat.congr fun N => ?_)
    refine sum_congr rfl fun j _ => ?_
    rw [tilt_pos (show (0:ℤ) < (j:ℤ)+1 by omega),tilt_neg (show -(j:ℤ) ≤ 0 by omega),
      mean_plus,mean_flip,mean_bern,mean_bern]
    rfl
  rw [he]
  exact hs

theorem tilt_mean (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) :
    TiltMean X c (hr.tilt ht c).mean := by
  unfold TiltMean tilt
  rw [mean_shift,Int.cast_one,add_sub_cancel_right]
  exact hr.bits_mean ht c

end OrderedLift

end
end HeatKernel.FirstFoot
