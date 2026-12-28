/-
Two elementary reverse-step inequalities give lower bounds in both scaled-time regimes.
-/
import ClassicalGroups.EnergyCriterion

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem tangent {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y-2 + exp (-y)*(y+2) := by
  let f := fun u => u-2 + exp (-u)*(u+2)
  have hd (u : ℝ) : HasDerivAt f (1 - exp (-u)*(u+1)) u := by
    have h := hasDerivAt_id' u
    refine ((h.sub_const 2).fun_add (h.neg.exp.fun_mul (h.add_const 2))).congr_deriv ?_
    simp;ring
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun u => (hd u).differentiableAt) fun u => ?_
    rw [(hd u).deriv,exp_neg,inv_mul_eq_div,sub_nonneg,div_le_one (exp_pos _)]
    exact add_one_le_exp _
  have he : f 0 = 0 := by norm_num [f]
  exact he ▸ hm hy

theorem valid_small (ht : 0 < t) : Valid t (polynomial 1 (-(2/t)) 0) := by
  intro z hz
  have h := mul_nonneg (div_nonneg hz ht.le) (tangent (mul_nonneg ht.le hz))
  rw [polynomial,polynomial,neg_mul t]
  linarith only [h,show z/t * (t*z - 2 + exp (-(t*z)) * (t*z+2)) =
      z^2 + -(2/t)*z + exp (-(t*z))*((-z)^2 + -(2/t)*(-z)) by field_simp;ring]

theorem valid_exp {d b : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hb : t*d ≤ b) :
    Valid t (polynomial 1 (-2*d) (d^2 - d^2*exp (-b)/8)) := by
  intro z hz
  have hp : 0 ≤ b := (mul_nonneg ht.le hd).trans hb
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  have hi : d^2/2 ≤ polynomial 1 (-2*d) (d^2 - d^2*exp (-b)/8) (-z) := by
    unfold polynomial
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg d)]
  rcases le_or_gt (t*z) (b+1) with h|h
  · have hh : exp (-b)/4 ≤ exp (-t*z) := by
      have hv : exp 1 ≤ 4 := by linarith [exp_one_lt_d9]
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<4)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
      rw [← exp_add,exp_le_exp];linarith
    have hu := mul_le_mul hh hi (by positivity) (exp_pos _).le
    unfold polynomial at *
    linarith [sq_nonneg (z-d)]
  have ha : 1 < t*(z-d) := by linarith
  have ht' : (t*d)^2 * exp (-b) ≤ 2 := by
    have hh := pow_div_factorial_le_exp b hp 2
    norm_num at hh
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    nlinarith [pow_le_pow_left₀ (mul_nonneg ht.le hd) hb 2]
  have hq : 0 ≤ polynomial 1 (-2*d) (d^2 - d^2*exp (-b)/8) z := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ht)
    unfold polynomial
    linarith [one_lt_pow₀ ha (by decide : (2:ℕ) ≠ 0)]
  exact add_nonneg hq (mul_nonneg (exp_pos _).le ((by positivity : 0 ≤ d^2/2).trans hi))
end
end HeatKernel.FirstFoot.Moves
