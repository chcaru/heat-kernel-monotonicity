/-
A confluent Vandermonde fixes the sign of the two-turn determinant.
-/
import FirstFoot.ZeroCofactor

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

open Terminal

variable {m σ : ℕ} {y : ℝ}

theorem cofactor_sum (m : ℕ) (y : ℝ) :
    (∑ j : Fin (m+2), (-1:ℝ)^j.val * ((top (m+1) (m+1) j:ℝ) *
      y^(top (m+1) (m+1) j-1)) * cofactor y j) =
      (y^m)^2 * Terminal.profile (consecutive m) := by
  rw [Fin.sum_univ_succ,sum_eq_single 0]
  · rw [cofactor_zero,cofactor_succ,top_tail,top_zero,top_succ,cons_top,top_zero,
      Fin.val_succ,Fin.val_zero,Fin.val_zero,Nat.add_sub_cancel,Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel,pow_succ y (m+1),pow_succ y m]
      ring
  · intro j _ hj
    rw [cofactor_succ,omit_top _ _ _ hj le_rfl,mul_zero,mul_zero]
  simp

theorem two_top (m σ : ℕ) (hy : |2*y| < 1) :
    Tendsto (fun t => (exp (t*cost (2*y) y))^2 * (bank m σ y 2).eval t (2*y*t))
      atTop (𝓝 ((y^m)^2 * Terminal.profile (consecutive m))) := by
  rw [← cofactor_sum]
  have hh (j : Fin (m+2)) :=
    ((centered_turn σ y (top (m+1) (m+1) j)).const_mul ((-1:ℝ)^j.val)).mul
      (cofactor_limit σ hy j)
  refine (tendsto_finsetSum univ (fun j _ => hh j)).congr fun t => ?_
  rw [value_order,show bank m σ y 2 = prepend (bank m σ y 1) σ y 1 from rfl,expand_first,mul_sum]
  exact sum_congr rfl fun j _ => by ring

end ThetaRows

end
end HeatKernel.FirstFoot
