/-
The real trace times the denominator is a sum of three paired frequencies. It gives the comparison solution.
-/
import ClassicalGroups.WeakSigns

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

def trace (x y : ℝ) := 2*cos x*cos y + cos (2*y)
def g (x y : ℝ) := 2*sin x*cos y
def k (x y : ℝ) := 2*sin y*(cos x+2*cos y)
def reference : Scalar := fun t x y => exp (-(8/3)*t) * trace x y
def weighted : Scalar := fun t x y => reference t x y * three t x y

theorem reference_x (t x y : ℝ) :
    HasDerivAt (fun r => reference t r y) (-(exp (-(8/3)*t) * g x y)) x := by
  apply (((((hasDerivAt_cos x).const_mul 2).mul_const (cos y)).add_const
    (cos (2*y))).const_mul _).congr_deriv
  unfold g
  ring

theorem reference_y (t x y : ℝ) :
    HasDerivAt (reference t x) (-(exp (-(8/3)*t) * k x y)) y := by
  apply ((((vertical x y).sub_const 3).const_mul (exp (-(8/3)*t))).congr_deriv
    (show exp (-(8/3)*t)*(-2*sin y*(cos x+2*cos y)) = _ by unfold k; ring)).congr_of_eventuallyEq
  exact Eventually.of_forall fun r => by unfold reference trace; ring

theorem mode_pair (u v : ℝ) :
    Flat (fun t x y => exp (-(SmallRanks.freq u v)*t) * sin (u*x) * cos (v*y)) := by
  convert! ((Flat.sine u v).add (Flat.sine u (-v))).scale (1/2) using 1
  funext t x y
  rw [show SmallRanks.freq u (-v) = SmallRanks.freq u v by simp [SmallRanks.freq],
    neg_mul v,← sub_eq_add_neg,sin_sub,sin_add]
  ring

theorem pair_sin (x y : ℝ) : sin x * sin y = (cos (x-y) - cos (x+y))/2 := by
  rw [cos_sub,cos_add]; ring

theorem pair_cos (x y : ℝ) : cos x * cos y = (cos (x-y) + cos (x+y))/2 := by
  rw [cos_sub,cos_add]; ring

theorem trace_sines (x y : ℝ) :
    trace x y * (sin x * sin (high x y) * sin (low x y)) =
      (sin x*cos (5*y) + sin (2*x)*cos (4*y) - sin (3*x)*cos y)/4 := by
  have h : sin (high x y) * sin (low x y) = (cos (3*y)-cos x)/2 := by
    rw [pair_sin,show high x y - low x y = 3*y by unfold high low; ring,
      show high x y + low x y = x by unfold high low; ring]
  rw [mul_assoc (sin x),h,trace]
  have h1 := pair_cos (3*y) y
  have h2 := pair_cos (3*y) (2*y)
  rw [show 3*y+y = 4*y by ring,show 3*y-y = 2*y by ring] at h1
  rw [show 3*y+2*y = 5*y by ring,show 3*y-2*y = y by ring] at h2
  rw [sin_two_mul,Real.sin_three_mul]
  linear_combination sin x * cos x * h1 + sin x/2 * h2 -
    sin x*cos y * (sin_sq_add_cos_sq x)

theorem weighted_free : Free weighted := by
  apply Free.flat
  convert! (((mode_pair 1 5).add (mode_pair 2 4)).subMultiple (mode_pair 3 1) 1).scale
    (1/4) using 1
  funext t x y
  rw [weighted,reference,three,mul_mul_mul_comm,← exp_add,trace_sines]
  norm_num [SmallRanks.freq]
  ring_nf


theorem cell_x (hc : cell true x y) : 0 ≤ x := by linarith [hc.1,hc.2.1]
theorem cell_y (hc : cell true x y) : y ≤ π/3 := by linarith [hc.2.1,hc.2.2.1]

theorem g_pos (hc : cell true x y) (hx : 0 < x) (hx' : x < π) : 0 < g x y :=
  mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hx hx')) (by linarith [triangle_cos hc])

theorem g_lower (hc : cell true x y) : sin x ≤ g x y := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (cell_x hc) hc.2.2.1
  unfold g
  nlinarith [triangle_cos hc]

theorem k_pos (hc : cell true x y) (hy : 0 < y) (hy' : y < π/3) : 0 < k x y := by
  have hp : 1/2 < cos y := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi hc.1 (by linarith [pi_pos]) hy'
  exact mul_pos (mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi hy (by linarith [pi_pos])))
    (by linarith [neg_one_le_cos x])

theorem g_control (hc : cell true x y) : 0 ≤ g x y ∧ g x y ≤ 2*x := by
  have hs := sin_nonneg_of_nonneg_of_le_pi (cell_x hc) hc.2.2.1
  exact ⟨hs.trans (g_lower hc),by unfold g; nlinarith [sin_le (cell_x hc),cos_le_one y]⟩

theorem k_control (hc : cell true x y) : 0 ≤ k x y ∧ k x y ≤ 6*y := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hc.1 (by linarith [cell_y hc,pi_pos])
  have hh : 0 ≤ cos x+2*cos y := by linarith [triangle_cos hc,neg_one_le_cos x]
  have hh' : cos x+2*cos y ≤ 3 := by linarith [cos_le_one x,cos_le_one y]
  exact ⟨mul_nonneg (by positivity) hh,by unfold k; nlinarith [sin_le hc.1]⟩
end
end HeatKernel.FirstFoot.Triangle
