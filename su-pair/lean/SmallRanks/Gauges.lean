/-
Check both rows including the sign at the reflecting base and the
vanishing conditions along the other sides.
-/
import SmallRanks.Rows

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {x y : ℝ}

theorem deriv_three_x (t x y : ℝ) (h : inside x y) :
    dx three t x y = hor x y * three t x y := by
  have he := (((hasDerivAt_sin x).fun_mul (high_x x y).sin).fun_mul (low_x x y).sin).const_mul
    (exp (-2*t))
  apply he.deriv.trans
  simp only [three,hor,ratio]
  field_simp [h.sx.ne',h.sh.ne',h.sl.ne']
  ring

theorem deriv_three_y (t x y : ℝ) (h : inside x y) :
    dy three t x y = ver x y * three t x y := by
  have he := ((((high_y x y).sin.const_mul (sin x)).fun_mul (low_y x y).sin).const_mul
    (exp (-2*t)))
  apply he.deriv.trans
  simp only [three,ver,ratio]
  field_simp [h.sh.ne',h.sl.ne']
  ring

theorem gauge_three : Gauge true three := by
  have hz (t x y) (_ : cell true x y) := three_zero (x := x) (y := y) t
  have hp (t x y) := three_positive (x := x) (y := y) t
  refine ⟨flat_three,hp,hz,fun _ _ => nonneg_cell hp hz,three_symm,
    ⟨hor,deriv_three_x,?_⟩,fun _ => ⟨ver,deriv_three_y,?_⟩⟩
  · intro x y h hy
    exact ⟨_,_,hor_slope h,by linarith [strength_order h hy],
      by linarith [strength_pos h.sx,strength_pos h.sh]⟩
  intro x y h hy
  exact ⟨_,_,ver_slope h,by linarith [strength_order h hy],by linarith [strength_pos h.sh]⟩

theorem gauge_two : Gauge false two := by
  have hp (t x y) (h : inside x y) : 0 < two t x y := mul_pos (exp_pos _) h.sx
  have hz (t x y) (h : cell false x y) (hh : 3*y = x ∨ x = π) : two t x y = 0 := by
    rcases hh with e|e
    · simp [two,← e,h.2.2.2 rfl]
    simp [two,e]
  refine ⟨flat_two,hp,hz,fun _ _ => nonneg_cell hp hz,fun _ _ _ => rfl,
    ⟨fun x _ => ratio x,?_,?_⟩,by simp⟩
  · intro t x y h
    apply ((hasDerivAt_sin x).const_mul (exp (-(1/2)*t))).deriv.trans
    simp only [two,ratio]
    field_simp [h.sx.ne']
  intro x y h _
  exact ⟨_,_,⟨ratio_smooth h.sx,contDiffAt_const,ratio_diff h.sx,
    hasDerivAt_const y _⟩,le_rfl,by linarith [strength_pos h.sx]⟩

end
end HeatKernel.FirstFoot.SmallRanks
