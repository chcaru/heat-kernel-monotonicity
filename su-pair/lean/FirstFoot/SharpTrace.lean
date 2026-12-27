/-
Two cofactors determine the first correction to a bordered determinant.
-/
import FirstFoot.SharpPivots

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {m : ℕ}

theorem trace_top (m : ℕ) : traceTerm (consecutive (m+1)) = Terminal.profile (consecutive m) := by
  rw [traceTerm,cons_top,sum_eq_single 0,top_tail,Fin.val_zero,pow_zero,one_mul]
  · intro j _ hj
    rw [omit_top _ _ _ hj le_rfl,mul_zero]
  · simp

theorem trace_rest (j : Fin (m+1)) :
    traceTerm (consecutive (m+2) ∘ j.succ.succAbove) =
      Terminal.profile (consecutive (m+1) ∘ j.succAbove) := by
  rw [traceTerm,sum_eq_single 0,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
  · congr 1
    funext i
    rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,Fin.succ_succAbove_succ,
      cons_top (m+1),top_succ]
  · intro i _ hi
    cases m with
    | zero => exact (hi (by omega)).elim
    | succ m =>
      rw [profile_zero _ 0, mul_zero]
      cases i using Fin.cases
      · contradiction
      next i =>
        rw [Function.comp_apply,Function.comp_apply,Fin.succ_succAbove_zero,
          Fin.succ_succAbove_zero,cons_top (m+1+1),top_zero]
        omega
  · simp

theorem head_value (m : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin (m+1), (-1:ℝ)^j.val * g (consecutive (m+1) j) *
      Terminal.profile (consecutive (m+1) ∘ j.succAbove)) =
      g m * Terminal.profile (consecutive m) := by
  rw [cons_top,sum_eq_single 0,top_zero,top_tail,Fin.val_zero,pow_zero,one_mul]
  · intro j _ hj
    rw [omit_top _ _ _ hj le_rfl,mul_zero]
  · simp

theorem head_next (m : ℕ) (g : ℕ → ℝ) :
    (∑ j : Fin (m+2), (-1:ℝ)^j.val * g (consecutive (m+2) j) *
      traceTerm (consecutive (m+2) ∘ j.succAbove)) =
      (g (m+1) - g m) * Terminal.profile (consecutive m) := by
  rw [Fin.sum_univ_succ]
  have he := top_tail (m+1) (m+1)
  rw [← cons_top] at he
  rw [he,trace_top,Fin.val_zero,pow_zero,one_mul]
  have hu : consecutive (m+2) 0 = m+1 := by rw [cons_top,top_zero]
  have hs (j : Fin (m+1)) : consecutive (m+2) j.succ = consecutive (m+1) j := by
    rw [cons_top (m+1),top_succ]
  simp only [hu,hs,trace_rest,Fin.val_succ,pow_succ,mul_neg_one,neg_mul,sum_neg_distrib]
  rw [head_value,sub_mul,sub_eq_add_neg]

theorem wave_amplitude (m : ℕ) : amplitude (m+1) m = -(2:ℝ)^m := by
  rw [amplitude,wave,Int.natAbs_one,mul_one,pow_succ,mul_right_comm,← mul_pow]
  norm_num

end Sharp

end
end HeatKernel.FirstFoot
