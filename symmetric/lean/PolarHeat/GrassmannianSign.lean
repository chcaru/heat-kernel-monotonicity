/-
Exact sign of the correction for Gr₃⁺(ℝ⁸), without appealing to transcendence.
-/
import PolarHeat.TransportFunction

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



def coefficient := -(-4*gp (1/3)+2*gp (2/3))/2

lemma formula :
    coefficient = 405/4 - 27*√3/4*π - 6*π^2 := by
  have he : ct (1/3) = π / √3 := by
    have h := f_third
    change 1/(1/3:ℝ) - ct (1/3) = _ at h
    linarith
  have hf : ct (2/3) = -(π / √3) := by
    have h := f_two_thirds
    change 1/(2/3:ℝ) - ct (2/3) = _ at h
    linarith
  rw [coefficient,gp,gp,he,hf]
  unfold rt
  have hs : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hu : 0 < √3 := by positivity
  field_simp
  ring_nf
  linear_combination (48*π^2+216*π*√3)*hs

lemma sign : 0 < coefficient := by
  rw [formula]
  have hs : √3 < 7/4 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  nlinarith [pi_pos,pi_lt_d2,mul_lt_mul_of_pos_right hs pi_pos]
end
end PolarHeat.ClassicalType.Triple
