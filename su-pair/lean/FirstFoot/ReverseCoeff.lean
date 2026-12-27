/-
Inversion, unit change of the turn and transport by a full period.
-/
import FirstFoot.ReverseBank
import FirstFoot.IntegralCoeff
import FirstFoot.SlopePeriod

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {t : ℝ}

theorem reverse_coeff (m : ℕ) (ht : 0 < t) (y : ℝ) :
    Edge.coeff m t (-y) = fun k => (-1)^m * Edge.coeff m t y (-k) := by
  refine (Edge.coeff_spec m ht (-y)).unique fun x => ?_
  rw [reverse_eval]
  have hs := (Equiv.neg ℤ).hasSum_iff.mpr (Edge.coeff_spec m ht y (-x))
  refine (hs.mul_left _).congr_fun fun k => ?_
  simp only [Function.comp_apply,Equiv.neg_apply,Int.cast_neg,
    show (-(k:ℝ)+y)* -x=(k+ -y)*x by ring ]
  ring

theorem turn_complement (m : ℕ) (ht : 0 < t) (y : ℝ) (k : ℤ) :
    Edge.coeff m t (1-y) k = Edge.coeff m t y (-(k+1)) := by
  rw [show 1-y = -y+↑(1:ℤ) by simp [sub_eq_neg_add],coeff_turn m ht,Pi.smul_apply,
    smul_eq_mul,slide,reverse_coeff m ht,← mul_assoc]
  have h : wave m 1 = (-1)^m := by simp [wave]
  rw [← h,wave_sq,one_mul]

theorem reverse_period (m : ℕ) (ht : 0 < t) (y : ℝ) (k : ℤ) :
    Edge.coeff m t (1-y) (m-k) =
      exp ((2*(k+y)-(m+1))*t) * Edge.coeff m t y k := by
  rw [turn_complement m ht,SlopeLimit.period m ht,show -(↑m-k+1)+↑(m+1:ℕ) = k by omega]
  simp only [Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_natCast]
  congr 2
  ring

end Gaussian

end
end HeatKernel.FirstFoot
