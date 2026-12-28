/-
Sharp conditional second-moment bounds on every translate of the integers.
-/
import ClassicalGroups.ExpectedPayment

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def g (b x : ℝ) := exp (-b*x^2)
def second (b x : ℝ) := g b x*x^2
def excess (b x : ℝ) := g b x*(x^2-0.26)

variable {b u x : ℝ}

theorem exp_rate (hb : 5.5 ≤ b) : exp (-b) ≤ 1/240 := by
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (exp_half.le.trans (exp_le_exp.mpr hb))

theorem nearest (hb : 5.5 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    excess b u + excess b (u-1) ≤ -0.01*g b u := by
  let d := 1/2-u
  have h0 : 0 ≤ d := sub_nonneg.mpr hu.2
  have h1 : d ≤ 1/2 := by unfold d;linarith [hu.1]
  have hh : (1+d) ≤ (1-d)*exp (2*b*d) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (show 0 ≤ 1-d by linarith))
    have h : 1 ≤ (1-d)*b := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h h0]
  have he : g b u = g b (u-1) * exp (2*b*d) := by
    rw [g,g,← exp_add];unfold d;congr 1;ring
  have hp : (1+d)*g b (u-1) ≤ (1-d)*g b u := by
    rw [he,mul_comm (g _ _) (exp _),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (exp_pos _).le
  have h := mul_le_mul_of_nonneg_left hp h0
  unfold d at h
  unfold excess
  linarith only [h,show 0 < g b (u-1) from exp_pos _]

theorem outer_right (hb : 5.5 ≤ b) (hu : 0 ≤ u) :
    second b (1+u) ≤ g b u/240 := by
  have h1 : (1+u)^2 ≤ exp (2*b*u) := by
    rw [show 2*b*u = b*u+b*u by ring,exp_add,sq]
    have hh := add_one_le_exp (b*u)
    have h : 1+u ≤ exp (b*u) := by nlinarith
    exact mul_self_le_mul_self (by positivity) h
  have he : g b (1+u)*exp (2*b*u) = g b u*exp (-b) := by
    rw [g,g,← exp_add,← exp_add];congr 1;ring
  exact (mul_le_mul_of_nonneg_left h1 (show 0 ≤ g b (1+u) from (exp_pos _).le)).trans
    (he.le.trans (by linarith only [mul_le_mul_of_nonneg_left (exp_rate hb) (show 0 ≤ g b u from (exp_pos _).le)]))

theorem outer_left (hb : 5.5 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) (1/2)) :
    second b (2-u) ≤ g b u/14400 := by
  have h : g b (2-u) ≤ g b u*exp (-b)^2 := by
    rw [g,g,sq (exp _),← exp_add,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu.2 (show 0 ≤ b by linarith)]
  have hh := h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_rate hb) 2) (show 0 ≤ g b u from (exp_pos _).le))
  have he : (2-u)^2 ≤ 4 := by nlinarith [hu.1,hu.2]
  unfold second
  linarith only [hh,mul_le_mul_of_nonneg_left he (show 0 ≤ g b (2-u) from (exp_pos _).le)]
end
end HeatKernel.FirstFoot.Ensemble
