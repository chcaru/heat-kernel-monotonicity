/-
The full infinite sum follows its nearest lift with an error smaller than every inverse power.
-/
import FirstFoot.EndCost

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {l : ℤ} {y v : ℝ}

theorem nearest (σ k : ℕ) (h : |v-2*(l+y)| < 1) :
    Fast (fun t => exp (t*cost v (l+y))*moment σ k y t (v*t))
      (wave σ l*(l+y)^k) := by
  have hu := (scaled_sum σ k l y v one_pos).summable.norm
  apply Fast.compare (gap_pos h) (C := ∑' j, ‖scaledAtom σ k l y v 1 j‖)
  intro t ht
  have hd := (scaled_sum σ k l y v (zero_lt_one.trans_le ht)).sub
    (hasSum_ite_eq l (wave σ l*(l+y)^k))
  rw [← Real.norm_eq_abs,← hd.tsum_eq,← tsum_mul_left]
  have hs := hd.summable.norm
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun j => ?_) (hu.mul_left _))
  by_cases hj : j = l
  · subst j
    simp only [scaled_expr,sub_self,mul_zero,exp_zero,mul_one,↓reduceIte,norm_zero]
    positivity
  rw [if_neg hj,sub_zero]
  exact scaled_bound _ _ h ht hj

theorem origin (σ k : ℕ) (h : |v| < 1) :
    Fast (fun t => moment σ k 0 t (v*t)) (if k = 0 then 1 else 0) := by
  have he := nearest σ k (l := 0) (y := 0) (v := v) (by simpa using h)
  simpa [cost,wave,zero_pow_eq] using he

end Terminal

end
end HeatKernel.FirstFoot
