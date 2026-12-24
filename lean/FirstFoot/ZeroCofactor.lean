/-
Only two cofactors survive at the double endpoint.
-/
import FirstFoot.ZeroDouble

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

open Terminal

variable {m σ : ℕ} {y : ℝ}

def cofactor (y : ℝ) (j : Fin (m+2)) :=
  ∑ i : Fin (m+1), (-1:ℝ)^i.val * y^(top (m+1) (m+1) (j.succAbove i)) *
    Terminal.profile ((top (m+1) (m+1) ∘ j.succAbove) ∘ i.succAbove)

theorem cofactor_limit (σ : ℕ) (hy : |2*y| < 1) (j : Fin (m+2)) :
    Tendsto (fun t => exp (t*cost (2*y) y) *
      minorAt (top (m+1) (m+1) ∘ j.succAbove) (bank m σ y 1) t (2*y*t))
      atTop (𝓝 (cofactor y j)) := by
  simpa only [Int.cast_zero,zero_add,source,wave,Int.natAbs_zero,mul_zero,pow_zero,
    one_mul,Function.comp_apply,cofactor] using one_limit (l := 0) (y := y) σ hy (by simp)
      (top (m+1) (m+1) ∘ j.succAbove)

theorem cofactor_zero (m : ℕ) (y : ℝ) :
    cofactor y (0 : Fin (m+2)) = y^m * Terminal.profile (consecutive m) := by
  unfold cofactor
  rw [top_tail,cons_top,sum_eq_single 0]
  · rw [top_tail,Fin.succAbove_zero,top_succ,cons_top,top_zero,Fin.val_zero,pow_zero,one_mul]
  · intro i _ hi
    rw [omit_top _ _ _ hi le_rfl,mul_zero]
  simp

theorem cofactor_succ (y : ℝ) (j : Fin (m+1)) :
    cofactor y j.succ = y^(m+1) * Terminal.profile (top m m ∘ j.succAbove) := by
  unfold cofactor
  rw [sum_eq_single 0]
  · rw [Function.comp_assoc,top_omit,Fin.succ_succAbove_zero,top_zero,Fin.val_zero,pow_zero,one_mul]
  · intro i _ hi
    rw [twice_omit _ _ _ hi,mul_zero]
  simp

end ThetaRows

end
end HeatKernel.FirstFoot
