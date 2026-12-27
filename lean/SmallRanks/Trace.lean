/-
Initial profile on the two angle planes. In the triangle the
vertical sign uses cos y ≥ 1/2, including at the central vertex.
-/
import SmallRanks.Peak
import SmallRanks.Polynomial

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

theorem phase_re (x : ℝ) : (phase (x/(2*π))).re = cos x := by
  have h := phase_shift (x/(2*π)) 0
  rw [neg_zero,Turns.turn] at h
  simpa [mul_div_cancel₀ x (by positivity : (2:ℝ)*π ≠ 0)] using h

theorem pair_trace (x y : ℝ) : bump (pair_reduction.group x y) = 2 + 2*cos x := by
  rw [bump_value]
  change (2:ℕ) + (point (pair x y)).trace.re = (2:ℝ) + 2*cos x
  rw [point,Matrix.trace_diagonal,Complex.re_sum,Fin.sum_univ_two]
  simp only [Function.comp_apply,pair0,pair1,phase_re,cos_neg,Nat.cast_ofNat]
  ring

theorem triple_trace (x y : ℝ) :
    bump (triple_reduction.group x y) = 3 + 2*cos x*cos y + cos (2*y) := by
  rw [bump_value]
  change (3:ℕ) + (point (triple x y)).trace.re = (3:ℝ) + 2*cos x*cos y + cos (2*y)
  rw [point,Matrix.trace_diagonal,Complex.re_sum,Fin.sum_univ_three]
  simp only [Function.comp_apply,triple0,triple1,triple2,phase_re,Nat.cast_ofNat,
    neg_mul,cos_neg,cos_add,cos_sub]
  ring

theorem vertical (x y : ℝ) :
    HasDerivAt (fun r => 3 + 2*cos x*cos r + cos (2*r))
      (-2*sin y*(cos x + 2*cos y)) y := by
  apply ((((hasDerivAt_cos y).const_mul (2*cos x)).const_add 3).fun_add
    ((hasDerivAt_id' y).const_mul 2).cos).congr_deriv
  rw [sin_two_mul]
  ring

theorem triangle_cos {x y : ℝ} (hc : cell true x y) : 1/2 ≤ cos y := by
  rw [← cos_pi_div_three]
  exact cos_le_cos_of_nonneg_of_le_pi hc.1 (by linarith [pi_pos])
    (by linarith [hc.2.1,hc.2.2.1])

end
end HeatKernel.FirstFoot.SmallRanks
