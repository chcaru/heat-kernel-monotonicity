/-
A degree-uniform geometric majorant with the desired small error for all orders.
-/
import ClassicalGroups.RateDefect

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem defect_bound (w : Scale m T z) (q : ℕ) :
    |defect m T z q| ≤ 2*24^q*(err m z*ell m T) := by
  have hp := ell_pos w
  have hn := err_pos w
  have ht := w.pos
  induction q using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [defect,ell];exact mul_nonneg hn.le hp.le
    | 1 => simpa [defect] using amp_second w
    | q+2 =>
      let a := (m:ℝ)+q+2
      have ha : 0 < a := by unfold a;positivity
      have hz : 2*T ≤ 12*m := by nlinarith [w.right,w.eq]
      have hb : 2*T+q+1 ≤ 12*a := by unfold a;linarith
      have hc : 2*T ≤ 12*a := by linarith
      have he : 1 ≤ a*err m z := le_trans (err_cost w)
        (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ a by unfold a;linarith) hn.le)
      apply le_of_mul_le_mul_left _ ha
      conv_lhs =>
        lhs
        rw [← abs_of_pos ha]
      rw [← abs_mul,show a=(m:ℝ)+q+2 from rfl,defect_eq w]
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (defect_cost w q)).trans ?_)
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*T+q+1),abs_mul,
        abs_of_pos (by positivity : 0 < 2*T)]
      have h1 := mul_le_mul hb (ih (q+1) (by omega)) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul hc (ih q (by omega)) (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right he (show 0 ≤ 288*24^q * ell m T by positivity)
      refine (add_le_add (add_le_add h1 h2) (le_trans (one_mul _).ge h3)).trans ?_
      rw [pow_succ _ (q+1),pow_succ _ q]
      change _ ≤ a * _
      linarith only [show 0 ≤ a * 24^q * err m z * ell m T by positivity]

def target (z : ℝ) (q : ℕ) := if q = 0 then rho z else (-rate z)^q

theorem match_main (w : Scale m T z) (q : ℕ) :
    |principal m T q - target z q * ell m T| ≤ 2*24^q*(err m z * ell m T) := by
  by_cases h : q = 0
  · rw [principal,target,if_pos h,if_pos h,h,pow_zero,mul_one]
    have hm := amp_first w
    linarith [abs_nonneg (firstRow m T - rho z*ell m T)]
  rw [principal,target,if_neg h,if_neg h,neg_eq_neg_one_mul (rate z),mul_pow,mul_assoc,← mul_sub,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact defect_bound w q

def L := 2+exp 36

theorem L_pos : 0 < L := by unfold L;positivity

def deviation (m : ℕ) (T z : ℝ) (q : ℕ) := amp m T q / ell m T - target z q

theorem majorant (w : Range m T z) (hh : tilt m + 1 ≤ m/3) (q : ℕ) :
    |deviation m T z q| ≤ L * err m z * 24^q := by
  have hp := ell_pos w.toScale
  have hm := w.rank
  have hx := err_pos w.toScale
  have hn : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hg : ell m T / m^2 ≤ err m z * ell m T := by
    rw [div_eq_mul_one_div,mul_comm (err m z)]
    exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity)
      (show (m:ℝ) ≤ m^2 by nlinarith)).trans (inv_le_err w.toScale)) hp.le
  have ht := (remainder w hh q).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num : (14:ℝ) ≤ 24) q)
      hg (by positivity) (by positivity)) (exp_pos _).le)
  rw [deviation,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,L,mul_comm (ell m T) (target _ _)]
  have he := match_main w.toScale q
  refine (abs_sub_le _ (principal m T q) _).trans ?_
  refine (add_le_add ht he).trans_eq ?_
  ring
end
end HeatKernel.FirstFoot.Layer
