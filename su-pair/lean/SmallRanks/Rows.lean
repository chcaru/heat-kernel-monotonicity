/-
The two logarithmic slopes and their first derivatives on the
open triangle. The angular coordinates have reciprocal metric
coefficients one half and one sixth.
-/
import SmallRanks.Cotangents

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {x y : ℝ}

theorem hor_slope (h : inside x y) :
    Slope hor x y (-strength x - (strength (high x y) + strength (low x y))/4)
      (3*(strength (low x y)-strength (high x y))/4) := by
  constructor
  · unfold hor
    exact (ratio_smooth h.sx).add ((((ratio_smooth h.sh).comp x
      (by unfold high;fun_prop : ContDiffAt ℝ 2 (fun r => high r y) x)).add
      ((ratio_smooth h.sl).comp x
      (by unfold low;fun_prop : ContDiffAt ℝ 2 (fun r => low r y) x))).div_const 2)
  · unfold hor
    exact contDiffAt_const.add ((((ratio_smooth h.sh).comp y
      (by unfold high;fun_prop : ContDiffAt ℝ 2 (high x) y)).add
      ((ratio_smooth h.sl).comp y
      (by unfold low;fun_prop : ContDiffAt ℝ 2 (low x) y))).div_const 2)
  · refine ((ratio_diff h.sx).fun_add ((((ratio_diff h.sh).comp x (high_x x y)).fun_add
      ((ratio_diff h.sl).comp x (low_x x y))).div_const 2)).congr_deriv ?_; ring
  refine (((((ratio_diff h.sh).comp y (high_y x y)).fun_add
    ((ratio_diff h.sl).comp y (low_y x y))).div_const 2).const_add (ratio x)).congr_deriv ?_; ring

theorem ver_slope (h : inside x y) :
    Slope ver x y (3*(strength (low x y)-strength (high x y))/4)
      (-9*(strength (high x y)+strength (low x y))/4) := by
  constructor
  · unfold ver
    exact (contDiffAt_const.mul (((ratio_smooth h.sh).comp x
      (by unfold high;fun_prop : ContDiffAt ℝ 2 (fun r => high r y) x)).sub
      ((ratio_smooth h.sl).comp x
      (by unfold low;fun_prop : ContDiffAt ℝ 2 (fun r => low r y) x)))).div_const 2
  · unfold ver
    exact (contDiffAt_const.mul (((ratio_smooth h.sh).comp y
      (by unfold high;fun_prop : ContDiffAt ℝ 2 (high x) y)).sub
      ((ratio_smooth h.sl).comp y
      (by unfold low;fun_prop : ContDiffAt ℝ 2 (low x) y)))).div_const 2
  · refine (((((ratio_diff h.sh).comp x (high_x x y)).fun_sub
      ((ratio_diff h.sl).comp x (low_x x y))).const_mul 3).div_const 2).congr_deriv ?_; ring
  refine (((((ratio_diff h.sh).comp y (high_y x y)).fun_sub
    ((ratio_diff h.sl).comp y (low_y x y))).const_mul 3).div_const 2).congr_deriv ?_; ring

end
end HeatKernel.FirstFoot.SmallRanks
