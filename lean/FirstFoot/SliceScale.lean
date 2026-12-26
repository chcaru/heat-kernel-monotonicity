/-
Remove the nonzero common prefactor and the prescribed tilt of coefficient j.
-/
import FirstFoot.SliceAmplitude

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

variable {y : ℝ}

def leading (d j : ℕ) (y : ℝ) := y^d*(1-y)^j

theorem leading_pos (d j : ℕ) (hy : 0 < y) (hu : y < 1) :
    0 < leading d j y := mul_pos (pow_pos hy _) (pow_pos (sub_pos.mpr hu) _)

def factor (d j : ℕ) (t : ℝ) := ((-1:ℝ)^j / constant d j)*commonFactor d j t

theorem scaled_amplitude (d j : ℕ) (y : ℝ) :
    ((-1:ℝ)^j / constant d j) * amplitude d j y = leading d j y := by
  have hn := constant_ne d j
  rw [amplitude,leading,show 1-y = (-1:ℝ)*(y-1) by ring,mul_pow]
  field_simp

def total (d j : ℕ) (y s t : ℝ) :=
  factor d j t * exp (-(j*s)) * Sharp.value (d+j) y (tilt d j s t) t

def tangent (d j : ℕ) (y s t : ℝ) :=
  factor d j t * exp (-(j*s)) * Sharp.tangent (d+j) y (tilt d j s t) t

theorem total_limit (d j : ℕ) (s : ℝ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (total d j y s) atTop (𝓝 (leading d j y)) := by
  have hh := ((value_limit d j s hy hu).mul_const (exp (-(j*s)))).const_mul
    ((-1:ℝ)^j / constant d j)
  rw [ladder_value,mul_assoc (constant _ _ * _),← exp_add,add_neg_cancel,exp_zero,mul_one,
    ← amplitude,scaled_amplitude] at hh
  exact hh.congr fun t => by unfold total factor; ring

theorem tangent_limit' (d j : ℕ) (s : ℝ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (tangent d j y s) atTop (𝓝 (leading d j y * rate d j y)) := by
  have hh := ((tangent_limit d j s hy hu).mul_const (exp (-(j*s)))).const_mul
    ((-1:ℝ)^j / constant d j)
  rw [ladder_rate d j hy hu,mul_assoc (amplitude _ _ _ * _),← exp_add,add_neg_cancel,
    exp_zero,mul_one,← mul_assoc,scaled_amplitude] at hh
  exact hh.congr fun t => by unfold tangent factor; ring

end SliceLimit

end
end HeatKernel.FirstFoot
