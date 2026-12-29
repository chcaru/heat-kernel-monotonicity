/-
Exact trigonometric comparisons for the exceptional systems. The signs need only rational bounds on π and square roots.
-/
import PolarHeat.ThirdSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section




lemma cot_complement (x : ℝ) : cot (π-x) = -cot x := by
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,cos_pi_sub,sin_pi_sub,neg_div]

lemma cot_double {x : ℝ} (hs : sin x ≠ 0) (hc : cos x ≠ 0) :
    cot x - 2*cot (2*x) = tan x := by
  rw [cot_eq_cos_div_sin,cot_eq_cos_div_sin,tan_eq_sin_div_cos,sin_two_mul,cos_two_mul']
  field_simp
  ring

lemma cot_half {x : ℝ} (hs : sin (2*x) ≠ 0) :
    cot x = (1+cos (2*x))/sin (2*x) := by
  rw [sin_two_mul] at hs
  have hc := right_ne_zero_of_mul hs
  have hn := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  rw [cot_eq_cos_div_sin,sin_two_mul,cos_two_mul]
  field_simp
  ring

lemma fifth_pos : 0 < sin (π/5) := sin_pos_of_pos_of_lt_pi
  (by positivity) (by linarith [pi_pos])

lemma fifth_bound : 2/3 < tan (π/5) := by
  have hh : 0 < cos (π/5) := by rw [cos_pi_div_five];positivity
  have hs : √5 < 9/4 := by rw [sqrt_lt (by norm_num) (by norm_num)];norm_num
  have hc : cos (π/5) < 13/16 := by rw [cos_pi_div_five];linarith
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hh]
  nlinarith [sin_sq_add_cos_sq (π/5),fifth_pos]

lemma cot_one_eighth : cot (π/8) = √2+1 := by
  have he : 2*(π/8) = π/4 := by ring
  have hs : sin (2*(π/8)) ≠ 0 := by rw [he,sin_pi_div_four];positivity
  rw [cot_half hs,he,cos_pi_div_four,sin_pi_div_four,div_eq_iff (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma cot_three_eighths : cot (3*π/8) = √2-1 := by
  have he : 2*(3*π/8) = π-π/4 := by ring
  have hs : sin (2*(3*π/8)) ≠ 0 := by rw [he,sin_pi_sub,sin_pi_div_four];positivity
  rw [cot_half hs,he,cos_pi_sub,sin_pi_sub,cos_pi_div_four,sin_pi_div_four,
    div_eq_iff (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
end
end PolarHeat.Exceptional
