/-
Control coefficients beyond the last row at all orders without a factorial loss.
-/
import ClassicalGroups.RowWeights

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem row_zero (a : ℕ) (T : ℝ) :
    (↑(a+1:ℕ):ℝ)*row (a+1) 0 T = 2*T*row a 0 T := by
  rw [row,row,constant,constant,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

theorem high (w : Scale m T z) (q : ℕ) (hb : b ≤ m) :
    2^b * |row (m+q) b T| ≤ 2^m * ell m T * 14^q := by
  induction q generalizing b with
  | zero =>
    simpa [abs_of_pos (row_pos w le_rfl hb)] using reach w le_rfl hb
  | succ q ih =>
    let H := 2^m * ell m T * 14^q
    have ht := w.pos
    have hp : 0 < H := by have := ell_pos w;unfold H;positivity
    have he : 2*T ≤ 12*m := by nlinarith [w.eq,w.right]
    have hh : (m:ℝ) ≤ ↑(m+q+1:ℕ) := by push_cast;linarith
    have hi : (b:ℝ) ≤ m := by exact_mod_cast hb
    have ha := mul_le_mul_of_nonneg_left (ih hb) (show 0 ≤ 2*T by positivity)
    rw [← add_assoc,pow_succ _ q,← mul_assoc]
    change _ ≤ H*14
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < ↑(m+q+1:ℕ))
    rw [mul_left_comm]
    conv_lhs =>
      rhs
      lhs
      rw [← abs_of_nonneg (show (0:ℝ) ≤ ↑(m+q+1:ℕ) by positivity)]
    rw [← abs_mul]
    have hu : (2*T+2*b)*H ≤ (↑(m+q+1:ℕ):ℝ)*(H*14) := by nlinarith
    apply le_trans _ hu
    cases b with
    | zero =>
      rw [row_zero,abs_mul,abs_of_pos (by positivity : 0 < 2*T)]
      simp only [Nat.cast_zero,pow_zero,one_mul,mul_zero,add_zero] at ha ⊢
      exact ha
    | succ b =>
      rw [column_step _ _ ht]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*T),abs_mul,
        abs_of_pos (by positivity : 0 < (↑(b+1:ℕ):ℝ)),mul_add,add_mul]
      apply add_le_add
      · rw [mul_left_comm]; exact ha
      rw [pow_succ]
      have hh' := mul_le_mul_of_nonneg_left (ih (by omega : b ≤ m))
        (show (0:ℝ) ≤ 2*↑(b+1:ℕ) by positivity)
      convert hh' using 1
      ring

theorem unit_abs (a b : ℕ) (ht : 0 < T) {k : ℤ} (hk : |k| = 1) :
    |B a b (k:ℝ) T| = |row a b T| := by
  have h1 : |B a b (1:ℝ) T| = |row a b T| := by simp [reverse a b ht,abs_mul,abs_pow]
  rcases ((abs_eq (by decide : (0:ℤ) ≤ 1)).mp hk) with e|e
  · simpa [e] using h1
  have he : B a b (-1:ℝ) T = (-1)^(a+b)*B a b 1 T := by
    rw [B,B,mul_sum]
    refine sum_congr rfl fun l hl => ?_
    by_cases h : b < l
    · simp [Nat.choose_eq_zero_of_lt h]
    have hv : a+b = b-l+(a-l)+2*l := by simp only [mem_range] at hl;omega
    rw [hv,pow_add,pow_add,pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,mul_one,
      one_pow,mul_one,mul_one,mul_pow]
    ring
  simpa [e,he,abs_mul,abs_pow] using h1
end
end HeatKernel.FirstFoot.Layer
