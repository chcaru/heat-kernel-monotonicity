/-
For the extra column only the largest order contributes in the limit.
-/
import FirstFoot.EndProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {m a : ℕ} {l : ℤ} {v y : ℝ}

theorem omit_top (m a : ℕ) (j : Fin (m+1)) (hj : j ≠ 0) (ha : m ≤ a) :
    profile (top m a ∘ j.succAbove) = 0 := by
  cases m with
  | zero => exact (hj (by omega)).elim
  | succ m =>
    cases j using Fin.cases
    · contradiction
    next j =>
      apply profile_zero _ 0
      rw [Function.comp_apply,Fin.succ_succAbove_zero,top_zero]
      exact ha

theorem top_tail (m a : ℕ) :
    top m a ∘ (0 : Fin (m+1)).succAbove = consecutive m := by
  funext i
  rw [Function.comp_apply,Fin.succAbove_zero,top_succ]

def source (σ : ℕ) (l : ℤ) (y : ℝ) (k : ℕ) := wave σ l*(l+y)^k

theorem one_limit (σ : ℕ) (h : |v| < 1) (hd : |v-2*(l+y)| < 1) (w : Orders (m+1)) :
    Tendsto (fun t => exp (t*cost v (l+y))*minorAt w (bank m σ y 1) t (v*t))
      atTop (𝓝 (∑ j, (-1:ℝ)^j.val * source σ l y (w j) * profile (w ∘ j.succAbove))) := by
  have hh (j : Fin (m+1)) :=
    (((nearest σ (w j) hd).limit).const_mul ((-1:ℝ)^j.val)).mul
      (common_limit σ h (w ∘ j.succAbove))
  refine (tendsto_finsetSum univ (fun j _ => hh j)).congr fun t => ?_
  rw [bank,Gaussian.expand w (has_lower m σ y 0),mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [bank,pureColumn]
  ring

theorem one_top (σ : ℕ) (h : |v| < 1) (hd : |v-2*(l+y)| < 1) (ha : m ≤ a) :
    Tendsto (fun t => exp (t*cost v (l+y))*minorAt (top m a) (bank m σ y 1) t (v*t))
      atTop (𝓝 (source σ l y a * profile (consecutive m))) := by
  have hh := one_limit σ h hd (top m a)
  rw [sum_eq_single 0,top_zero,top_tail,Fin.val_zero,pow_zero,one_mul] at hh
  · exact hh
  · intro j _ hj
    rw [omit_top _ _ _ hj ha,mul_zero]
  · simp

theorem value_order (f : Heat (m+1)) (t x : ℝ) :
    f.eval t x = minorAt (top m m) f t x := by
  rw [← cons_top,trace_eval]
  rfl

theorem slope_order (f : Heat (m+1)) (t x : ℝ) :
    f.slope t x = minorAt (top m (m+1)) f t x := by
  change step 1 (minor (f.p t x)) (consecutive (m+1)) = _
  rw [first_order]
  exact (Matrix.det_transpose (Matrix.of (f.p t x ∘ top m (m+1)))).symm

end Terminal

end
end HeatKernel.FirstFoot
