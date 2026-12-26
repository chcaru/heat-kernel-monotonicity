/-
The original paper tail at any positive coefficient j, with its convergence.
-/
import FirstFoot.PaperWeights

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

def tailAt (j : ℕ) (a : Coeff) (x : ℝ) :=
  ∑' k : ℤ, if k ≤ j then (h a x - k) * (a k/a j) * exp ((k-j:ℝ)*x) else 0

theorem slope_from (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    Laurent.slope (weightsFrom m p ht y x) = h (coeff m t y) x - (p+1:ℝ) := by
  have hn := (eval_pos hm ht hy hu x).ne'
  have hc := (coeff_pos hm ht hy hu (p+1)).ne'
  have he : h (coeff m t y) x = eval (D (coeff m t y)) x / eval (coeff m t y) x := by
    rw [h]
    congr 1
    exact tsum_congr fun j => by rw [D]; ring
  unfold Laurent.slope totalSum
  rw [(sum_from_first m p ht y x).tsum_eq,(sum_from m p ht y x).tsum_eq,he]
  field_simp

theorem tailAt_sum (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    HasSum (fun k : ℤ => if k ≤ p+1 then (h (coeff m t y) x - k) *
      (coeff m t y k / coeff m t y (p+1)) * exp ((k-(p+1):ℝ)*x) else 0)
      (stein (weightsFrom m p ht y x)) := by
  apply (Equiv.addRight (p+1:ℤ)).hasSum_iff.mp
  refine (stein_formula (sum_from m p ht y x).summable
    (sum_from_first m p ht y x).summable).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,slope_from p hm ht hy hu,weightsFrom_eq]
  push_cast
  rw [add_sub_cancel_right]
  split_ifs <;> first | omega | ring

theorem tailAt_eq (p : ℕ) (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    tailAt (p+1) (coeff m t y) x = stein (weightsFrom m p ht y x) := by
  unfold tailAt
  push_cast
  exact (tailAt_sum p hm ht hy hu x).tsum_eq

end Edge

end
end HeatKernel.FirstFoot
