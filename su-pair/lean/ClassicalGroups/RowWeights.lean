/-
Diagonal similarity by powers of two controls every entry in a unit shift.
-/
import ClassicalGroups.DiagonalDecay

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem move_first (w : Scale m T z) (ha : a+1 ≤ m) (hb : b ≤ m) :
    2*row a b T ≤ row (a+1) b T := by
  have he := ratio_half w (by omega : a ≤ m) hb
  have hi : (↑(a+1:ℕ):ℝ) ≤ m := by exact_mod_cast ha
  have hz : 4*↑(a+1:ℕ) ≤ 2*T := by nlinarith [w.left,w.eq]
  have hh := (ratio w ha hb).1
  rw [row,row,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have := w.pos
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (2:ℝ)*↑(a+1:ℕ) by positivity),
    mul_le_mul_of_nonneg_right hz hh.le]

theorem move_second (w : Scale m T z) (ha : a ≤ m) (hb : b ≤ m) :
    row a b T ≤ 2*row a (b+1) T := by
  have hh := ratio_half w hb ha
  rw [symmetric b a,symmetric _ a] at hh
  have := w.pos
  rw [row,row,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem reach (w : Scale m T z) (ha : a ≤ m) (hb : b ≤ m) :
    2^b * row a b T ≤ 2^a * ell m T := by
  have h1 : 2^b * row a b T ≤ 2^m * row a m T := by
    induction hb using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ b h ih =>
      refine le_trans ?_ ih
      rw [pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (move_second w ha h.le) (by positivity)
  refine h1.trans ?_
  clear h1 hb
  induction ha using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ a h ih =>
    have hh := mul_le_mul_of_nonneg_left (move_first w h le_rfl)
      (show (0:ℝ) ≤ 2^m by positivity)
    rw [pow_succ] at ih
    linarith only [hh,ih]

theorem ell_one (w : Scale m T z) : 1 ≤ ell m T := by
  simpa [row,constant] using reach w (a:=0) (b:=0) (by omega) (by omega)
end
end HeatKernel.FirstFoot.Layer
