/-
Check that a rational row fits the degree and scaled time and pays for the Casimir lower bound.
-/
import ClassicalGroups.ProfileBounds

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

def costLimit := fixed 4500000

theorem costLimit_eq : costLimit.value = 9/2 := by rw [costLimit,fixed_eq];norm_num

theorem lit14 : (14:RatPoint).value = 14 := by rw [value_lit];norm_num
theorem lit49 : (49:RatPoint).value = 49 := by rw [value_lit];norm_num

def Window.test (W : Window) (z : RatPoint) :=
  decide (0 < W.N) && (0:RatPoint).lt W.l && costLimit.le W.l && W.u.le 14 &&
  (decide (W.N ≤ 49) || (↑W.N:RatPoint).le (low (W.l-costLimit))) &&
  (z.le (49*high W.u) || z.le (high costLimit))

def InBand (n : ℕ) (t : ℝ) := 49 ≤ n ∧ n*t ≤ log n + 9/2

theorem count_bound (h : InBand n t) : exp (n*t-9/2) ≤ n := by
  have hn : 0 < n := by have := h.1;omega
  exact (exp_le_exp.mpr (show n*t-9/2 ≤ log (n:ℝ) by linarith [h.2])).trans_eq
    (exp_log (by positivity))

theorem Window.fit {W : Window} {z : RatPoint} (H : W.test z = true)
    (h : InBand n t) (hl : W.l.value ≤ n*t) (hu : n*t ≤ W.u.value) :
    Inside W n t ∧ z.value ≤ n*exp (-(n*t)) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    le_true,lt_true,lit0,lit14,lit49,value_mul,value_nat,costLimit_eq] at H
  obtain ⟨⟨⟨⟨⟨hN,hp⟩,hc⟩,he⟩,h1⟩,h2⟩ := H
  have ht : 0 < t := pos_of_mul_pos_right (hp.trans_le hl) (Nat.cast_nonneg n)
  constructor
  · refine ⟨ht,h.1,?_,hN,hl,hu⟩
    rcases h1 with hh|hh
    · exact hh.trans h.1
    have ha := low_le (W.l-costLimit) (by rw [value_sub,costLimit_eq];linarith)
    rw [value_sub,costLimit_eq] at ha
    exact_mod_cast hh.trans (ha.trans ((exp_le_exp.mpr (sub_le_sub hl le_rfl)).trans
      (count_bound h)))
  rcases h2 with hh|hh
  · exact hh.trans (mul_le_mul (by exact_mod_cast h.1)
      ((high_le W.u he).trans (exp_le_exp.mpr (neg_le_neg hu))) (by
        rw [high,value_mul,value_pow,low,value_pow];positivity) (by positivity))
  have hh' := hh.trans (high_le costLimit (by rw [costLimit_eq];norm_num))
  rw [costLimit_eq] at hh'
  apply hh'.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (count_bound h) (exp_pos _).le)
  rw [← exp_add,show n*t-9/2 + -(n*t) = -(9/2) by ring]
end
end HeatKernel.FirstFoot.Ensemble
