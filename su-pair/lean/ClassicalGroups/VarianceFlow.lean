/-
Time evolution and the Casimir-free covariance with the squared sum.
-/
import ClassicalGroups.MeanEnergy

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem symmetric_zero : Symmetric 0 := Or.inl rfl
theorem symmetric_half : Symmetric (1/2) := .inr (.inl rfl)
theorem symmetric_neg : Symmetric (-(1/2)) := .inr (.inr rfl)

theorem R_even (ht : 0 < t) (n : ℕ) (s : ℝ) : R n t (-s) = R n t s := by
  have he : (fun x => L n t (-x)) = L n t := funext (even_L ht n)
  have h := congrArg (fun f => iteratedDeriv 2 f s) he
  rw [iteratedDeriv_comp_neg,iteratedDeriv_succ,iteratedDeriv_one,L_second ht] at h
  norm_num at h
  exact h.resolve_right ht.ne'

theorem rate_of_R (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun u => R (n+2) u 0)
      (R (n+2) t 0*(R (n+1) t (1/2) - R (n+3) t (1/2))) t := by
  have hl : HasDerivAt (fun u => log (R (n+2) u 0))
      (-energy (n+1) t (-(1/2)) + -energy (n+3) t (1/2) - 2*(-energy (n+2) t 0)) t := by
    refine (((symmetric_neg.L_time ht (n+1)).fun_add (symmetric_half.L_time ht (n+3))).fun_sub
      ((symmetric_zero.L_time ht (n+2)).const_mul 2)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with r hr
    simpa using congrFun (log_toda hr (n+1)) 0
  have h1 := energy_step symmetric_neg (by rw [neg_add_cancel];exact symmetric_zero) ht n
  have h2 := energy_step symmetric_zero (by rw [zero_add];exact symmetric_half) ht (n+1)
  rw [neg_add_cancel,R_even ht] at h1
  rw [zero_add] at h2
  refine (hl.exp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with r hr
    exact (exp_log (R_pos hr _ _)).symm
  rw [exp_log (R_pos ht _ _)]
  congr 1
  linarith only [h1,h2]

theorem cov_Q (ht : 0 < t) (n : ℕ) :
    HasSum (fun m : Config (n+2) => law t 0 m * (Q 0 m*S 0 m^2))
      ((energy (n+2) t 0 + R (n+3) t (1/2) - R (n+1) t (1/2)) * R (n+2) t 0) := by
  let U := fun m : Config (n+2) => volume m * S 0 m^2
  let V := fun r => R (n+2) r 0 * H (n+2) r 0
  have h (r : ℝ) (hr : 0 < r) : HasSum (terms U (Q 0) r) (V r) := by
    refine ((symmetric_zero.squares hr (n+2)).mul_right (H (n+2) r 0)).congr_fun fun m => ?_
    have := H_pos (n+2) hr 0
    unfold terms U law mass
    field_simp
  have he := (laplace_time (Q_nn _) h ht).unique
    ((rate_of_R ht n).fun_mul (symmetric_zero.H_time ht (n+2)))
  have hs := (insert_sum (Q_nn _) (fun r hr => (h r hr).summable) ht).hasSum.div_const
    (H (n+2) t 0)
  convert hs using 1 <;> try rfl
  · funext m;unfold insert terms U law mass; ring
  rw [eq_div_iff (H_pos _ ht _).ne']
  linarith only [he]
end
end HeatKernel.FirstFoot.Ensemble
