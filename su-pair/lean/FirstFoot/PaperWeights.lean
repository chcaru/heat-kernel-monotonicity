/-
The zeroth and first unnormalized moments after restoring the original determinant exponents.
-/
import FirstFoot.IndexedWeights
import FirstFoot.EdgeTail

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

theorem weightsFrom_eq (m p : ℕ) (ht : 0 < t) (y x : ℝ) (k : ℤ) :
    weightsFrom m p ht y x k =
      coeff m t y (k+(p+1))/coeff m t y (p+1) * exp (k*x) := by
  rw [← add_assoc,coeff_eq m ht y,coeff_eq m ht y]
  simp only [weightsFrom,Pi.smul_apply,smul_eq_mul,stretch,slide,div_eq_mul_inv]
  ring

theorem sum_from (m p : ℕ) (ht : 0 < t) (y x : ℝ) :
    HasSum (weightsFrom m p ht y x)
      (exp (-((p:ℝ)+1)*x) * eval (coeff m t y) x / coeff m t y (p+1)) := by
  have hs := (Equiv.addRight (p+1:ℤ)).hasSum_iff.mpr (coeff_rapid m ht y x).hasSum
  refine ((hs.mul_left (exp (-((p:ℝ)+1)*x))).div_const _).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,stretch,weightsFrom_eq,← mul_assoc,← exp_add]
  push_cast
  rw [show -((p:ℝ)+1)*x+(k+(p+1:ℝ))*x = k*x by ring]
  ring

theorem sum_from_first (m p : ℕ) (ht : 0 < t) (y x : ℝ) :
    HasSum (D (weightsFrom m p ht y x))
      (exp (-((p:ℝ)+1)*x) * eval (D (coeff m t y)) x / coeff m t y (p+1) -
        ((p:ℝ)+1)*(exp (-((p:ℝ)+1)*x) * eval (coeff m t y) x / coeff m t y (p+1))) := by
  have hs := (Equiv.addRight (p+1:ℤ)).hasSum_iff.mpr
    (rapid_D (coeff_rapid m ht y) x).hasSum
  refine (((hs.mul_left (exp (-((p:ℝ)+1)*x))).div_const _).sub
    ((sum_from m p ht y x).mul_left _)).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,stretch,D,D,weightsFrom_eq,
    ← mul_assoc (exp (-((p:ℝ)+1)*x)),← exp_add]
  push_cast
  rw [show -((p:ℝ)+1)*x+(k+(p+1:ℝ))*x = k*x by ring]
  ring

end Edge

end
end HeatKernel.FirstFoot
