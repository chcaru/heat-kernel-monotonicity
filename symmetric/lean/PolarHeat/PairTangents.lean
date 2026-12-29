/-
Cotangent addition laws for the signed rank-three radial operator.
-/
import PolarHeat.RegularAngles

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section


variable {x y z : ℝ} {u v u' v' m s : ℝ}


def Z (x : ℝ) := cos (2*x)
def Y (x : ℝ) := 2*sin (2*x)

lemma cot_sin (hx : sin x ≠ 0) : cot x * sin x = cos x := by
  rw [cot_eq_cos_div_sin,div_mul_cancel₀ _ hx]

lemma short (hx : sin x ≠ 0) : cot x * Y x = 2*(1+Z x) := by
  rw [Y,sin_two_mul,Z,cos_two_mul]
  linear_combination 4 * cos x * cot_sin hx

lemma times (x y t u v : ℝ) : mix x y (u*t) (v*t) = mix x y u v * t := by
  unfold mix;ring

lemma add_mix (x y u v i j : ℝ) : mix x y (u+i) (v+j) = mix x y u v + mix x y i j := by
  unfold mix;ring

lemma spin_pair (h : sin (x-y) ≠ 0 ∧ sin (x+y) ≠ 0) :
    mix x y (sin x*cos y) (sin y*cos x) = 2*cos x*cos y := by
  rw [mix,mul_comm (sin y),← sin_sub,← sin_add,cot_sin h.1,cot_sin h.2,cos_sub,cos_add]
  ring

lemma first_pair (h : sin (x-y) ≠ 0 ∧ sin (x+y) ≠ 0) :
    mix x y (Y x) (Y y) = 4*(Z x + Z y) := by
  have he : Y x - Y y = 4*cos (x+y)*sin (x-y) := by
    rw [Y,Y,sin_two_mul,sin_two_mul,cos_add,sin_sub]
    linear_combination -4*sin x*cos x * sin_sq_add_cos_sq y + 4*sin y*cos y * sin_sq_add_cos_sq x
  have hf : Y x + Y y = 4*cos (x-y)*sin (x+y) := by
    rw [Y,Y,sin_two_mul,sin_two_mul,cos_sub,sin_add]
    linear_combination -4*sin x*cos x * sin_sq_add_cos_sq y - 4*sin y*cos y * sin_sq_add_cos_sq x
  rw [mix,he,hf,mul_left_comm (cot (x-y)),mul_left_comm (cot (x+y)),cot_sin h.1,cot_sin h.2,
    cos_add,cos_sub,Z,Z,cos_two_mul',cos_two_mul']
  linear_combination 4*(cos x^2-sin x^2)*sin_sq_add_cos_sq y +
    4*(cos y^2-sin y^2)*sin_sq_add_cos_sq x

lemma second_pair (h : sin (x-y) ≠ 0 ∧ sin (x+y) ≠ 0) :
    mix x y (Y x*Z y) (Y y*Z x) = 4*(1+Z x*Z y) := by
  have he : Y x * Z y - Y y * Z x = Y (x-y) := by
    rw [Y,Y,Y,Z,Z,mul_sub,sin_sub];ring
  have hf : Y x * Z y + Y y * Z x = Y (x+y) := by
    rw [Y,Y,Y,Z,Z,mul_add,sin_add];ring
  rw [mix,he,hf,short h.1,short h.2,Z,Z,Z,Z,mul_sub,mul_add 2 x y,cos_sub,cos_add]
  ring
end
end PolarHeat.ClassicalType.Band
