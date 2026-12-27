/-
Spatial and temporal formulas after subtracting a fixed multiple of the base determinant.
-/
import FirstFoot.MixedScore

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y c : ℝ}

def upper (m : ℕ) (y : ℝ) := bank m (m+1) y 1
def tangent (m : ℕ) (y : ℝ) := (bank m (m+1) y 2).tangent

def A (m : ℕ) (ht : 0 < t) (c : ℝ) := coefficients m 1 (m+1) ht c

def P (m : ℕ) (ht : 0 < t) (c y : ℝ) := (A m ht c).normal y 0
def B (m : ℕ) (ht : 0 < t) (c y : ℝ) := (A m ht c).gradient y 0

theorem rapid_P (m : ℕ) (ht : 0 < t) (c y : ℝ) : Rapid (P m ht c y) :=
  rapid_smul ((A m ht c).bound.rapid _) _

theorem rapid_B (m : ℕ) (ht : 0 < t) (c y : ℝ) : Rapid (B m ht c y) :=
  rapid_add (rapid_smul ((A m ht c).bound.rapid _) _)
    (rapid_smul ((A m ht c).bound_d.rapid _) _)

theorem P_zero (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) : P m ht c y 0 = 1 := by
  simp only [P,Series.normal,add_zero,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hn]

theorem B_eq (m : ℕ) (ht : 0 < t) (c y : ℝ) :
    B m ht c y =
      offset ((A m ht c).f y 0) (ratio (rowA m c y) (rowB m c y) t)
        ((A m ht c).f y) ((A m ht c).d y) := by
  funext j
  simp only [B,A,Series.gradient,offset,ratio,atTime,rowA,rowB,byTime_base _ _ _ _ ht,
    byTime_change _ _ _ _ ht,add_zero,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

theorem B_zero (m : ℕ) (ht : 0 < t) (c y : ℝ) : B m ht c y 0 = 0 := by
  rw [B_eq]
  simp only [A,offset,ratio,atTime,rowA,rowB,byTime_base _ _ _ _ ht,byTime_change _ _ _ _ ht,
    Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  by_cases hh : (coefficients m 1 (m+1) ht c).f y 0 = 0
  · simp [hh]
  rw [div_mul_cancel₀ _ hh,sub_self,mul_zero]

theorem eval_P (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) (x : ℝ) :
    (upper m y).eval t x =
      (A m ht c).f y 0 * exp ((y+1)*x) * Wronskians.value c (P m ht c y) x := by
  have he := normal_value (A m ht c) c y x 0 (by simpa using hn)
  simp only [add_zero] at he
  rw [P,he,upper,coefficient_value _ _ _ ht c,Nat.cast_one,one_mul]
  rfl

theorem unscaled (m : ℕ) (ht : 0 < t) (x c y g : ℝ) :
    (tangent m y).eval t x - (x+g)*(upper m y).eval t x =
      exp ((y+1)*x) * (Wronskians.value c (atTime (rowB m c y) t) x -
        g*Wronskians.value c (atTime (rowA m c y) t) x) := by
  rw [mul_sub,atTime,atTime,rowA,rowB,← byTime_value _ _ _ _ _ _ ht,
    mul_left_comm (exp _) g,← byTime_value _ _ _ _ _ _ ht,stripped_one,stripped_zero]
  unfold upper tangent
  ring

end Mixed

end
end HeatKernel.FirstFoot
