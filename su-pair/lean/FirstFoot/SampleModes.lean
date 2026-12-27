/-
Recovery from the two remaining modes on every circle.
-/
import FirstFoot.SampleVertical
import Mathlib.Analysis.Fourier.AddCircle

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

open Set MeasureTheory
open scoped Interval

local instance posPeriod : Fact (0 < 2*π) := ⟨by positivity⟩

variable {F : ℂ → ℂ}

theorem Rolls.period (hr : Rolls F) (x : ℝ) : Function.Periodic (fun t => F (pt x t)) (2*π) := by
  intro t
  change F (pt x (t+2*π)) = F (pt x t)
  rw [show pt x (t+2*π) = pt x t + turn by simp [pt,turn]; ring,hr.step]

def onCircle (hd : Differentiable ℂ F) (hr : Rolls F) (x : ℝ) : C(AddCircle (2*π),ℂ) where
  toFun := (hr.period x).lift
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
    change Continuous (fun t => F (pt x t))
    exact hd.continuous.comp (by unfold pt; fun_prop)

theorem circle_val (hd : Differentiable ℂ F) (hr : Rolls F) (x t : ℝ) :
    onCircle hd hr x t = F (pt x t) :=
  (hr.period x).lift_coe t

theorem char_eq (k : ℤ) (t : ℝ) :
    (@_root_.fourier (2*π) k) t = Complex.exp ((k:ℂ)*(t*Complex.I)) := by
  rw [fourier_coe_apply,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem on_coeff (hd : Differentiable ℂ F) (hr : Rolls F) (x : ℝ) (k : ℤ) :
    fourierCoeff (onCircle hd hr x) k = Complex.exp ((k:ℂ)*x) * coeff F k := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,coeff,
    vertical_eq (mode_diff hd k) (mode_rolls hr k) 0 x,mul_smul_comm,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smul_eq_mul,circle_val,char_eq,mode,← mul_assoc (Complex.exp _),← Complex.exp_add,Int.cast_neg]
  congr 2
  unfold pt
  ring

theorem two_modes (hd : Differentiable ℂ F) (hr : Rolls F)
    (hh : ∀ k, k ≠ 0 → k ≠ -1 → coeff F k = 0) (z : ℂ) :
    F z = coeff F 0 + coeff F (-1) * Complex.exp (-z) := by
  let p := onCircle hd hr z.re
  let S : Finset ℤ := {0,-1}
  have hf (k : ℤ) (hk : k ∉ S) : fourierCoeff p k = 0 := by
    simp [S] at hk
    rw [show p = onCircle hd hr z.re from rfl,on_coeff,hh k hk.1 hk.2,mul_zero]
  have hs : Summable (fourierCoeff p) := (hasSum_sum_of_ne_finset_zero hf).summable
  have he := has_pointwise_sum_fourier_series_of_summable hs (z.im : AddCircle (2*π))
  have hw := he.unique (hasSum_sum_of_ne_finset_zero (s := S)
    (fun k hk => by rw [hf k hk,zero_smul]))
  simp only [p,S,circle_val,show pt z.re z.im = z from Complex.re_add_im _,
    sum_pair (by decide : (0:ℤ) ≠ -1),on_coeff,char_eq,smul_eq_mul,
    Int.cast_zero,zero_mul,Complex.exp_zero,one_mul,mul_one,Int.cast_neg,Int.cast_one,
    neg_one_mul] at hw
  rw [hw]
  congr 1
  rw [mul_comm (Complex.exp _),mul_assoc,← Complex.exp_add,← neg_add,Complex.re_add_im]

end Sampling

end
end HeatKernel.FirstFoot
