/-
Normalize the exact covariance and isolate two lattice estimates.
-/
import ClassicalGroups.IntervalFit

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def MoveBound (n : ℕ) (t : ℝ) :=
  0.9*n*exp (-(n*t)) - fraction n t/(2*(n*t)*n) ≤ C n t/(n:ℝ)^2

def Translated (n : ℕ) (t : ℝ) := R n t (1/2) ≤ 0.26*(n:ℝ)^2

theorem bump_bound (hn : 49 ≤ n) (ht : 0 < t) {v : ℝ}
    (hv : 0 ≤ v) (hl : 1+v ≤ opposite (n-1) t)
    (hr : Translated (n+1) t) :
    bump n t/(n:ℝ)^2 ≤ 0.266-0.499*(1+v)/(n*t) := by
  have hy : (49:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  rw [opposite,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
    le_div_iff₀ (show 0 < (n:ℝ)-1 by linarith)] at hl
  have h1 : (1-1/(n:ℝ))*R (n+1) t (1/2)/(n:ℝ)^2 ≤ 0.266 := by
    unfold Translated at hr
    rw [Nat.cast_succ] at hr
    have hh : 0 ≤ (n:ℝ)-1 := by linarith
    field_simp
    have hq : 0 ≤ (0.006*n-0.26)*(n:ℝ)^2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [hp,hq,mul_le_mul_of_nonneg_left hr hh]
  have h2 : 0.499*(1+v)/(n*t) ≤ (1+1/(n:ℝ))*R (n-1) t (1/2)/(n:ℝ)^2 := by
    field_simp
    have hh : 0 ≤ (0.002*(n:ℝ)^2-1)*(1+v) := mul_nonneg (by nlinarith) (by linarith)
    linarith only [hh,mul_le_mul_of_nonneg_right hl (show 0 ≤ (n:ℝ)+1 by positivity)]
  rw [bump,sub_div]
  exact sub_le_sub h1 h2

theorem expense_upper (hn : 0 < n) (ht : 0 < t) {d r w : ℝ}
    (hd : 0 ≤ d) (hw : 0 < w) (he : w ≤ C n t/(n:ℝ)^2)
    (hv : fraction n t ≤ r) (hb : bump n t/(n:ℝ)^2 ≤ d) :
    expense n t*w ≤ r*(w+d)*C n t := by
  have hp : 0 < (n:ℝ)^2 := by positivity
  rw [le_div_iff₀ hp] at he
  rw [div_le_iff₀ hp] at hb
  have hc : 0 < C n t := lt_of_lt_of_le (by positivity) he
  rw [expense,mul_assoc]
  have hh : (C n t+bump n t)*w ≤ (w+d)*C n t := by
    linarith only [mul_le_mul_of_nonneg_right hb hw.le,mul_le_mul_of_nonneg_right he hd]
  rw [mul_assoc r]
  exact le_trans (mul_le_mul_of_nonneg_left hh (fraction_pos hn ht).le)
    (mul_le_mul_of_nonneg_right hv (by positivity))


theorem Estimates.negative {A q r v B d w : ℝ} (h : Estimates n t A q r v B)
    (hn : 49 ≤ n) (b : Fin n) (ht : 0 < t) (hr : Translated (n+1) t)
    (hd : 0 ≤ d) (hw : 0 < w)
    (he : w ≤ C n t/(n:ℝ)^2) (hb : (0.266-d)*(n*t) ≤ 0.499*(1+v))
    (test : r*(w+d)+4*A*B*w < w) :
    deriv (ShortTime.F b) t < 0 := by
  have hp := Fin.pos b
  have hc : 0 < C n t := pos_of_mul_pos_left (by simpa only [div_eq_mul_inv] using hw.trans_le he) (inv_nonneg.mpr (sq_nonneg (n:ℝ)))
  have hh : bump n t/(n:ℝ)^2 ≤ d := by
    apply (bump_bound hn ht h.vp h.vv hr).trans
    rw [sub_le_comm,le_div_iff₀ (by positivity)];exact hb
  refine frequency_test (by omega) b ht h.lo h.qsmall h.nonneg h.loss h.major ?_
  apply lt_of_mul_lt_mul_right _ hw.le
  have := h.nonneg
  linarith only [expense_upper hp ht hd hw he h.rv hh,mul_lt_mul_of_pos_right test hc,
    mul_le_mul_of_nonneg_right h.up (show 0 ≤ 4*B*C n t*w by positivity)]
end
end HeatKernel.FirstFoot.Ensemble
