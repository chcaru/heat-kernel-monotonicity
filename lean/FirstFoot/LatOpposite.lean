/-
The sign of the oriented denominator under inversion includes all the repeated turns.
-/
import FirstFoot.LatReflect

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

theorem orders_neg (u : Vec n) : orders (-u) = orders u := by
  funext i
  simp only [orders,Pi.neg_apply,neg_sub_neg,wall_symm (u _) (u i)]

theorem factor_neg (x : ℝ) :
    factor (-x) = (-1:ℝ)^(if wall x then 1 else 0 : ℕ) * (-1) * factor x := by
  simp only [factor,wall_neg,mul_neg,cos_neg,sin_neg]
  split <;> ring

theorem angular_sign (u : Vec n) (i : Fin n) :
    (∏ j, if i < j then factor ((-u) i - (-u) j) else 1) =
      ((-1:ℝ)^(orders u i) * (-1)^(consecutive n i)) *
      (∏ j, if i < j then factor (u i-u j) else 1) := by
  have h : consecutive n i = ∑ j : Fin n, if i < j then 1 else 0 := by
    have he := congrFun (orders_const (n := n) 0) i
    simpa only [orders,sub_self,wall_zero,and_true] using he.symm
  rw [h,orders,← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,
    ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [Pi.neg_apply,Pi.neg_apply,show -u i - -u j = -(u i-u j) by ring,factor_neg]
  by_cases hi : i < j <;> simp [hi]

theorem normal_neg (u : Vec n) : normal (-u) = phase (orders u)*normal u := by
  have he : sine (-u) = phase (orders u)*sine u := by
    rw [sine]
    simp only [angular_sign,prod_mul_distrib]
    rfl
  rw [normal,he,normal,factors,factors,orders_neg]
  ring

end Lattice

end
end HeatKernel.FirstFoot
