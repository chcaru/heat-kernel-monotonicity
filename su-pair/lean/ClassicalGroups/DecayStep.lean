/-
A three-site recurrence and explicit monotone envelope for the large-time range.
-/
import ClassicalGroups.AttenuationGain

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def Damp (n : ℕ) (t c : ℝ) := c*(n*t) ≤ attenuation n t

theorem basic_loss (hn : 0 < n) (ht : 0 < t) :
    1-fraction n t ≤ rate n t * attenuation n t := by
  rw [← div_le_iff₀' (rate_pos hn ht),attenuation_le n ht,← neg_div]
  exact ratio_le hn ht

theorem damp_of {c : ℝ} (hn : 0 < n) (ht : 0 < t) (hc : 0 ≤ c)
    (h : 9.87*c ≤ rate n t*attenuation n t) : Damp n t c := by
  apply le_of_mul_le_mul_left _ (rate_pos hn ht)
  rw [show rate n t*(c*(n*t)) = π^2*c by rw [rate];field_simp]
  exact (mul_le_mul_of_nonneg_right pi_sq_range.2 hc).trans h

theorem initial_loss (hn : 0 < n) (ht : 0 < t) (hb : 13.4 ≤ n*t) :
    Damp n t 0.063 := by
  have he := (fraction_lt hn ht).2
  have h : rate n t ≤ 0.74 := by
    rw [rate,div_le_iff₀ (by positivity)];linarith [pi_sq_range.2]
  exact damp_of hn ht (by norm_num) (le_trans (by linarith) (basic_loss hn ht))

theorem damp_decay {c : ℝ} (hn : 49 ≤ n) (ht : 0 < t) (hb : 13.4 ≤ n*t)
    (h0 : Damp n t c) (h1 : Damp (n-1) t c) (h2 : Damp (n+1) t c) :
    fraction n t ≤ 0.52*(n*t)*exp (-4*c*(n*t)) := by
  have hp : 0 < n := by omega
  have he : opposite n t ≤ 0.52*(n*t) := by
    have hh := translated hp ht (by linarith)
    rw [opposite,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh ht.le]
  have hg : 0 ≤ opposite n t := by linarith [opposite_ge hp ht,(fraction_lt hp ht).1]
  have hl (k : ℕ) (h : Damp k t c) : ratio k t ≤ exp (-(c*(k*t))) :=
    (attenuation_le k ht).mp h
  rw [ratio_identity hp ht]
  calc
    _ ≤ 0.52*(n*t)*exp (-(c*(n*t)))^2 * exp (-(c*((n-1:ℕ)*t))) *
        exp (-(c*((n+1:ℕ)*t))) := by
      have h0' := hl _ h0
      have h1' := hl _ h1
      have h2' := hl _ h2
      have := ratio_pos n ht
      have := ratio_pos (n-1) ht
      have := ratio_pos (n+1) ht
      gcongr
    _ = _ := by
      rw [mul_assoc (0.52*_ * _),mul_assoc, sq (exp _),← exp_add,← exp_add,← exp_add,
        Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,Nat.cast_succ]
      ring_nf


theorem decay_envelope {b c r : ℝ} (hb : 13.4 ≤ b) (hc : 0.063 ≤ c)
    (he : 0.52*13.4 ≤ r*exp (4*c*13.4)) :
    b^2*(0.52*b*exp (-4*c*b)) ≤ 13.4^2*r := by
  let d := 4*c*(b-13.4)/3
  have hh : b ≤ 13.4*exp d := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp d) (by norm_num))
    unfold d;nlinarith
  have hi := pow_le_pow_left₀ (show 0 ≤ b by linarith) hh 3
  rw [mul_pow,← exp_nat_mul,show (↑(3:ℕ):ℝ)*d=4*c*(b-13.4) by unfold d;norm_num;ring] at hi
  rw [show -4*c*b = -(4*c*b) by ring,exp_neg]
  have hk := mul_le_mul_of_nonneg_right he
    (show 0 ≤ 13.4^2*exp (4*c*(b-13.4)) by positivity)
  rw [show r*exp (4*c*13.4)*(13.4^2*exp (4*c*(b-13.4))) =
    13.4^2*r*exp (4*c*b) by
      rw [mul_mul_mul_comm,← exp_add,show 4*c*13.4+4*c*(b-13.4)=4*c*b by ring];ring] at hk
  field_simp
  rw [show b*4*c=4*c*b by ring]
  linarith only [hk,hi]
end
end HeatKernel.FirstFoot.Ensemble
