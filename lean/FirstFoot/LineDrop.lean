/-
Elementary kernel ratios in exponential coordinates.
-/
import FirstFoot.CircleComparison
import FirstFoot.GapWork

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace LineDrop

variable {a b c d g w : ℝ}

theorem pos (a : ℝ) : 0 < lineKernel a := by
  rw [← Circle.k_one]; exact Circle.at_one.pos _

theorem strict (ha : 0 ≤ a) (hab : a < b) : lineKernel b < lineKernel a := by
  rw [← Circle.k_one, ← Circle.k_one]
  exact Circle.k_strict Circle.at_one ha hab

theorem value (x : ℝ) :
    lineKernel x = 2*exp (-x)/(1+exp (-x))^2 := by
  have he : cosh x = ((exp (-x))⁻¹+exp (-x))/2 := by
    rw [cosh_eq, exp_neg, inv_inv]
  rw [lineKernel,he]
  field_simp
  ring

theorem loss (hcd : c ≤ d) (hw : d-c ≤ w) :
    lineKernel c-lineKernel d ≤ lineKernel c*Pressure.loss w := by
  have he : exp (-d) ≤ exp (-c) := exp_le_exp.mpr (by linarith only [hcd])
  have hx : exp (-c)*exp (-w) ≤ exp (-d) := by
    rw [← exp_add,exp_le_exp]; linarith only [hw]
  have hh : lineKernel c*exp (-w) ≤ lineKernel d := by
    rw [value,value,div_mul_eq_mul_div,mul_assoc]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (by norm_num))
      (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith only [he]) 2)
  rw [Pressure.loss]
  linarith only [hh]

theorem basic {v z : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hz : 0 < z) (hz' : z < 1) :
    2*(v*z)/(1+v*z)^2 ≤
      (2*v/(1+v)^2-2*(v*z)/(1+v*z)^2)*(4*z/(1-z)^2) := by
  have hu : (1-z)*(1+v)^2 ≤ 4*(1-z*v^2) := by
    have hv₁ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+v)
      (show 1+v ≤ 2 by linarith) 2
    have hv₂ := pow_le_pow_left₀ hv.le hv' 2
    linarith only [mul_le_mul_of_nonneg_left hv₁ (sub_pos.mpr hz').le,
      mul_le_mul_of_nonneg_left hv₂ hz.le]
  have he : (1+v*z)^2-z*(1+v)^2 = (1-z)*(1-z*v^2) := by ring
  have hz₁ := sub_pos.mpr hz'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu hz₁.le,he]

theorem first (ha : 0 ≤ a) (hg : 0 < g) :
    lineKernel (a+g) ≤ (lineKernel a-lineKernel (a+g))*
      (4*exp (-g)/(1-exp (-g))^2) := by
  rw [value,value, neg_add,exp_add]
  exact basic (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr ha)) (exp_pos _)
    (exp_lt_one_iff.mpr (neg_neg_of_pos hg))

end LineDrop

end
end HeatKernel.FirstFoot
