/-
Recover unscaled entries and differentiate by the column-order recurrence.
-/
import ClassicalGroups.LayerRatio

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def row (a b : ℕ) (T : ℝ) := (2*T)^a / (a.factorial:ℝ) * P a b T
def ell (m : ℕ) (T : ℝ) := row m m T
def W (m : ℕ) (T : ℝ) := exp (-T) * ell m T

theorem reverse (a b : ℕ) (ht : 0 < T) : B a b (1:ℝ) T = (-1:ℝ)^a * row a b T := by
  rw [B,row,EarlyPeak.P,EarlyPeak.ext_p a b (max a b) (le_max_right ..),mul_sum,mul_sum]
  symm
  rw [← sum_subset (s₁:=range (a+1)) (range_mono (show a+1 ≤ max a b+1 by omega))
    (fun i _ hi => by simp [Nat.choose_eq_zero_of_lt (show a < i by simp at hi;omega)])]
  refine sum_congr rfl fun i hi => ?_
  have h : i ≤ a := by simp at hi;omega
  rw [← Nat.factorial_mul_descFactorial h,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [EarlyPeak.u,one_pow,mul_one,mul_one,← mul_assoc,← mul_div_assoc,← mul_pow]
  rw [show (-1:ℝ)*(2*T) = -2*T by ring,show (-2*T)^a = (-2*T)^(a-i)*(-2*T)^i by
    rw [← pow_add,Nat.sub_add_cancel h]]
  have hp : (a.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  field_simp
  rw [mul_right_comm,← mul_pow,show -(2*T)*-(1/(2*T)) = 1 by field_simp,one_pow,one_mul]

theorem row_pos (w : Scale m T z) (ha : a ≤ m) (hb : b ≤ m) :
    0 < row a b T := by
  have := w.pos
  exact mul_pos (by positivity) (ratio w ha hb).1

theorem ell_pos (w : Scale m T z) : 0 < ell m T := row_pos w le_rfl le_rfl

theorem W_pos (w : Scale m T z) : 0 < W m T := mul_pos (exp_pos _) (ell_pos w)

theorem column_step (a b : ℕ) (ht : 0 < T) :
    (↑(a+1:ℕ):ℝ)*row (a+1) (b+1) T = 2*T*row a (b+1) T - ↑(b+1:ℕ)*row a b T := by
  rw [row,row,row,recurrence,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  field_simp
end
end HeatKernel.FirstFoot.Layer
