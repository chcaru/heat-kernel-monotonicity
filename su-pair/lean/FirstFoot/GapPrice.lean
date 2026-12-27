/-
The exact square-root price and the weaker form adapted to a circle kernel.
-/
import FirstFoot.PastImpulse
import FirstFoot.WorkBound
import FirstFoot.ProjectionBudget

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

variable {g d U B ν z : ℝ}

/-- The square form, valid without any division by B or by the gap difference. -/
theorem price_sq (hg : 0 < g) (hd : 0 ≤ d)
    (he : pressure g-pressure (g+d) ≤ 1/8)
    (hu : 0 ≤ U) (hb : U/2 ≤ B) (hν : 0 < ν)
    (hv : 2*work g d ≤ ν*U^2) :
    (loss d)^2*(exp (-g)*(1+2*exp (-g))) ≤ ν*B^2*(1-exp (-g))^4 := by
  have hz := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hg))
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hu (show U ≤ 2*B by linarith only [hb]) 2) hν.le
  apply (div_le_iff₀ (pow_pos hz 4)).mp
  rw [mul_div_assoc]
  linarith only [h₁,hv,work_exp hg hd he]

theorem price (hg : 0 < g) (hd : 0 ≤ d)
    (he : pressure g-pressure (g+d) ≤ 1/8)
    (hu : 0 ≤ U) (hb : U/2 ≤ B) (hν : 0 < ν)
    (hv : 2*work g d ≤ ν*U^2) :
    √(exp (-g)*(1+2*exp (-g)))/(√ν*(1-exp (-g))^2)*loss d ≤ B := by
  have hb' : 0 ≤ B := by linarith only [hb,hu]
  have hz := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hg))
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow, sq_sqrt (by positivity),sq_sqrt hν.le]
  linarith only [price_sq hg hd he hu hb hν hv]

theorem ratio_charge (hz : 0 < z) (hz' : z < 1) (hB : 0 ≤ B) (hν : 0 < ν)
    (hp : (loss d)^2*(z*(1+2*z)) ≤ ν*B^2*(1-z)^4) :
    loss d*(4*z/(1-z)^2) ≤ B*BlockCost.charge ν z := by
  have hc := BlockCost.charge_nonneg ν z
  have hk := sub_pos.mpr hz'
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1+2*z)
  have h₁ := congrArg (fun t : ℝ => B^2*(1-z)^4*t) (BlockCost.charge_sq hν hz)
  linarith only [h₁,mul_le_mul_of_nonneg_left hp hz.le]

end Pressure

end
end HeatKernel.FirstFoot
