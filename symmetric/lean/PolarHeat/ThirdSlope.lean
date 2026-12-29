/-
A strict sign for the tangential log amplitude at the thirds, avoiding transcendence arguments.
-/
import PolarHeat.JacobiLog
import Mathlib.Analysis.Real.Pi.Bounds

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



lemma fSlope_neg (y : ℝ) : fSlope (-y) = -fSlope y := by
  simp only [fSlope,mul_neg,cot_eq_cos_div_sin,sin_neg,cos_neg,div_neg]
  ring

lemma f_third : fSlope (1/3) = 3 - π / √3 := by
  rw [fSlope,show π * (1/3) = π/3 by ring,cot_eq_cos_div_sin,cos_pi_div_three,
    sin_pi_div_three]
  ring

lemma f_two_thirds : fSlope (2/3) = 3/2 + π / √3 := by
  rw [fSlope,show π * (2/3) = π - π/3 by ring,cot_eq_cos_div_sin,cos_pi_sub,
    sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
  ring

lemma third_sign : 2 * fSlope (1/3) - fSlope (2/3) < 0 := by
  have hl : 3/2 < π / √3 := by
    rw [lt_div_iff₀ (by positivity)]
    have hs : √3 < 2 := by rw [sqrt_lt (by norm_num) (by norm_num)]; norm_num
    linarith [pi_gt_three]
  rw [f_third,f_two_thirds]
  linarith
end
end PolarHeat
