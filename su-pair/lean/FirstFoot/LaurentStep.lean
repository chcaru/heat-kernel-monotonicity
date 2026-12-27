/-
The one-step recurrence identifies a pair of distinct factors.
-/
import FirstFoot.LaurentSites
import FirstFoot.TailsOne

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def root (X : ℤ → ℝ) (c : ℝ) (i : ℤ) := exp (c-X i)

theorem powers_step (a : ℝ) (k : ℤ) :
    powers a k = a * powers a (k-1) + (if k = 1 then a else 0) := by
  rcases lt_trichotomy k 1 with hk|hk|hk
  · rw [powers,powers,if_neg (by omega),if_neg (by omega),if_neg hk.ne]
    ring
  · norm_num [hk,powers]
  rw [powers,powers,if_pos (by omega),if_pos (by omega),if_neg hk.ne',
    show k.toNat = (k-1).toNat+1 by omega,pow_succ]
  ring

theorem tail_step (X : ℤ → ℝ) (c : ℝ) (i k : ℤ) :
    tail X c i k = root X c i * tail X c i (k-1) +
      (if k = 1 then root X c i * stepOne i else 0) +
      (if k = 0 then 1-stepOne i else 0) := by
  unfold tail odds stepOne root
  by_cases hi : i ≤ 0
  · simp only [if_pos hi,if_neg hi.not_gt,Pi.neg_apply,rev,mul_zero,ite_self,add_zero,sub_zero]
    rw [show -(k-1) = -k+1 by ring,powers_step _ (-k+1),add_sub_cancel_right,
      ← neg_sub c (X i),exp_neg]
    by_cases hk : k = 0
    · simp [hk,powers]
    rw [if_neg (by omega),if_neg hk]
    field_simp
    ring
  simp only [if_neg hi,if_pos (lt_of_not_ge hi),mul_one,sub_self,ite_self,add_zero]
  exact powers_step _ _

variable {X : ℤ → ℝ} {n : ℕ} {T c : ℝ}

theorem convolve_step {f : ℤ → ℝ} (hf : Summable f) (hr : OrderedLift n T X)
    (hi : Inside X c) (i k : ℤ) :
    conv f (tail X c i) k = root X c i * conv f (tail X c i) (k-1) +
      root X c i * stepOne i * f (k-1) + (1-stepOne i) * f k := by
  have h := tail_sum hr hi i
  refine (conv_sum hf h k).unique ?_
  refine ((((conv_sum hf h (k-1)).mul_left (root X c i)).add
    (hasSum_ite_eq (k-1) (root X c i*stepOne i*f (k-1)))).add
    (hasSum_ite_eq k ((1-stepOne i)*f k))).congr_fun fun j => ?_
  rw [tail_step X c i (k-j),show k-j-1 = k-1-j by ring]
  by_cases hj : j = k-1
  · subst j
    simp
    ring
  by_cases hj' : j = k
  · rw [if_neg hj]
    subst j
    simp
    ring
  rw [if_neg (show k-j ≠ 1 by omega),if_neg (show k-j ≠ 0 by omega),if_neg hj,if_neg hj']
  ring

theorem pair_step (hr : OrderedLift n T X) (hi : Inside X c) (i j : ℤ)
    {k : ℤ} (hk : k ≠ 0) :
    (root X c i - root X c j) * conv (tail X c i) (tail X c j) k =
      (root X c i*(1-stepOne j)+root X c j*stepOne j) * tail X c i k -
      (root X c j*(1-stepOne i)+root X c i*stepOne i) * tail X c j k := by
  have hu := convolve_step (tail_sum hr hi i) hr hi j k
  have hv := convolve_step (tail_sum hr hi j) hr hi i k
  rw [conv_comm (tail X c j) (tail X c i)] at hv
  have ha := tail_step X c i k
  have hb := tail_step X c j k
  rw [if_neg hk] at ha hb
  by_cases he : k = 1
  · rw [if_pos he] at ha hb
    linear_combination (root X c i)*hu - (root X c j)*hv -
      (root X c j*stepOne j)*ha + (root X c i*stepOne i)*hb
  rw [if_neg he] at ha hb
  linear_combination (root X c i)*hu - (root X c j)*hv -
    (root X c j*stepOne j)*ha + (root X c i*stepOne i)*hb
end Laurent

end
end HeatKernel.FirstFoot
