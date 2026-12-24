/-
Center the repeated turn column on its nearest lift.
-/
import FirstFoot.ZeroPositive

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

open Terminal

variable {m σ : ℕ} {y : ℝ}

theorem centered_turn (σ : ℕ) (y : ℝ) (k : ℕ) :
    Tendsto (fun t => exp (t*cost (2*y) y)*column σ y t (2*y*t) 1 k)
      atTop (𝓝 (k*y^(k-1))) := by
  have h (j : ℕ) : Fast (fun t => exp (t*cost (2*y) y)*moment σ j y t (2*y*t)) (y^j) := by
    simpa only [Int.cast_zero,zero_add,wave,Int.natAbs_zero,mul_zero,pow_zero,one_mul] using
      Terminal.nearest (v := 2*y) (l := 0) (y := y) σ j (by simp)
  have he := (h (k+1)).sub ((h k).scale y)
  rw [pow_succ,mul_comm (y^k),sub_self] at he
  have hh := ((h (k-1)).scale k).sub (he.multiply.scale 2)
  rw [mul_zero,sub_zero] at hh
  refine hh.limit.congr fun t => ?_
  simp only [column,act]
  ring

theorem expand_first (w : Orders (m+1)) (f : Heat m) (σ : ℕ) (y t x : ℝ) (r : ℕ) :
    minorAt w (prepend f σ y r) t x = ∑ j,
      (-1:ℝ)^j.val * column σ y t x r (w j) *
        minorAt (w ∘ j.succAbove) f t x := by
  rw [minorAt,table_prepend,det,Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,first]
  rfl

theorem top_omit (m : ℕ) (j : Fin (m+1)) :
    top (m+1) (m+1) ∘ j.succ.succAbove ∘ (0 : Fin (m+1)).succAbove =
      top m m ∘ j.succAbove := by
  funext i
  simp only [Function.comp_apply,Fin.succAbove_zero,Fin.succ_succAbove_succ,top_succ,cons_top]

theorem twice_omit (m : ℕ) (j i : Fin (m+1)) (hi : i ≠ 0) :
    Terminal.profile ((top (m+1) (m+1) ∘ j.succ.succAbove) ∘ i.succAbove) = 0 := by
  cases m with
  | zero => exact False.elim (hi (by omega))
  | succ m =>
    cases i using Fin.cases
    · contradiction
    next i =>
      apply profile_zero _ 0
      simp only [Function.comp_apply,Fin.succ_succAbove_zero,top_zero]
      omega

end ThetaRows

end
end HeatKernel.FirstFoot
