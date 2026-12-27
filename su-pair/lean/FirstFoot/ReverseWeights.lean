/-
Reflection exchanges the two sets of normalized Laurent weights and the two tails.
-/
import FirstFoot.ReverseCoeff
import FirstFoot.ReverseStein
import FirstFoot.PaperTail

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m p r : ℕ} {t y : ℝ}

theorem reverse_weights (hpr : p+1+(r+1) = m) (ht : 0 < t) (y x : ℝ) (k : ℤ) :
    weightsFrom m r ht (1-y) (2*t-x) (-k) = weightsFrom m p ht y x k := by
  rw [weightsFrom_eq,weightsFrom_eq,
    show -k+((r:ℤ)+1) = m-(k+((p:ℤ)+1)) by omega,
    show (r:ℤ)+1 = m-(p+1) by omega,reverse_period m ht,reverse_period m ht,
    mul_div_mul_comm,← exp_sub,mul_right_comm,← exp_add,mul_comm]
  push_cast
  congr 2
  ring

theorem reverse_tail (hpr : p+1+(r+1) = m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    tailAt (r+1) (coeff m t (1-y)) (2*t-x) =
      tailAt (p+1) (coeff m t y) x - (h (coeff m t y) x - (p+1:ℝ)) := by
  have hm : 0 < m := by omega
  rw [tailAt_eq r hm ht (by linarith) (by linarith),tailAt_eq p hm ht hy hu,← slope_from p hm ht hy hu]
  have hs := sum_from m p ht y x
  refine reverse_stein (reverse_weights hpr ht y x) hs.summable
    (sum_from_first _ _ ht _ _).summable (sum_from _ _ ht _ _).summable
    (sum_from_first _ _ ht _ _).summable ?_ ?_
  · rw [totalSum,hs.tsum_eq]
    exact (div_pos (mul_pos (exp_pos _) (eval_pos hm ht hy hu _)) (coeff_pos hm ht hy hu _)).ne'
  rw [weightsFrom_eq,zero_add,div_self (coeff_pos hm ht hy hu _).ne']
  simp

end Edge

end
end HeatKernel.FirstFoot
