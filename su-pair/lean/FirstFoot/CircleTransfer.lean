/-
An exact formula for transferring a secant from period 4T to period 2T.
The line kernel obeys the same doubling rule with no extra constant.
-/
import FirstFoot.CircleFactors
import FirstFoot.CircleMixed
import FirstFoot.CircleLarge

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def descentConst (T : ℝ) := (W T 0 0-K T 1 0)*(K T 0 0+K T 0 0)

variable {T x y : ℝ}

theorem descent_pos (ht : 0 < T) (hc : Compared (2*T)) : 0 < descentConst T := by
  have h2 : 0 < 2*T := by positivity
  have hs := hc.strict (left_mem_Icc.mpr h2.le) (right_mem_Icc.mpr h2.le) h2
  have h0 := at_zero.Kpos ht 0
  unfold descentConst
  rw [W_zero, mul_zero, period_split ht]
  exact mul_pos (by linarith only [hs]) (by positivity)

theorem line_convert (x : ℝ) : k 1 x = k 0 x / (k 0 x+1) := by
  simp only [k, add_zero]
  field_simp
  ring

theorem line_transfer (x y : ℝ) :
    (k 1 x-k 1 y)*(k 0 x+1)*(k 0 y+1)*(k 0 x+k 0 y) = 2*(k 1 (2*x)-k 1 (2*y)) := by
  have hx := at_zero.pos x
  have hy := at_zero.pos y
  rw [mul_sub, ← double_line, ← double_line, line_convert x, line_convert y]
  field_simp
  ring

theorem period_transfer (ht : 0 < T) (x y : ℝ) :
    (K T 1 x-K T 1 y)*(K T 0 x+K T 0 0)*(K T 0 y+K T 0 0)*(K T 0 x+K T 0 y) =
      descentConst T * (2*(K (2*T) 1 (2*x)-K (2*T) 1 (2*y))) := by
  have h1 : (K T 1 x-K T 1 y)*(K T 0 x+K T 0 0)*(K T 0 y+K T 0 0) =
      descentConst T * (K T 0 x-K T 0 y) := by
    unfold descentConst
    linear_combination (K T 0 x+K T 0 0) * mixed_zero ht y 0 -
      (K T 0 y+K T 0 0) * mixed_zero ht x 0
  rw [h1, ← double_square ht]
  ring

private theorem quotient_transfer {a b C u v X Y U r t s : ℝ}
    (hb : 0 < b) (hv : 0 < v) (hx : 0 < X) (hy : 0 < Y) (hu : 0 < U)
    (hp : a*X*Y*U = C*(2*u)) (hl : b*r*t*s = 2*v) :
    a/b = C*(u/v)*(s/U)*(r/X)*(t/Y) := by
  field_simp
  linear_combination v * hp - C*u * hl

theorem sec_transfer (ht : 0 < T) (hx : 0 ≤ x) (hxy : x < y) :
    sec (K T 1) x y = descentConst T * sec (K (2*T) 1) (2*x) (2*y) *
      ((k 0 x+k 0 y)/(K T 0 x+K T 0 y)) * ((k 0 x+1)/(K T 0 x+K T 0 0)) *
      ((k 0 y+1)/(K T 0 y+K T 0 0)) := by
  have h0 := at_zero.Kpos ht 0
  have h1 := at_zero.Kpos ht x
  have h2 := at_zero.Kpos ht y
  exact quotient_transfer (sub_pos.mpr (k_strict at_one hx hxy))
    (sub_pos.mpr (k_strict at_one (show 0 ≤ 2*x by positivity) (show 2*x < 2*y by linarith)))
    (by positivity) (by positivity) (by positivity) (period_transfer ht x y) (line_transfer x y)

end
end HeatKernel.FirstFoot.Circle
