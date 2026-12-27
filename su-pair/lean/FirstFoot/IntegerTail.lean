/-
Direct tail convergence, normalization invariance and exact transport through an entire period.
-/
import FirstFoot.IntegerWeights

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {j k : ℤ} {t y : ℝ}

theorem tailZ_sum (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) (x : ℝ) :
    HasSum (fun k : ℤ => if k ≤ j then (h (coeff m t y) x - k) *
      (coeff m t y k / coeff m t y j) * exp ((k-j:ℝ)*x) else 0)
      (stein (weightsZ j (coeff m t y) x)) := by
  apply (Equiv.addRight j).hasSum_iff.mp
  refine (stein_formula (weightsZ_sum m ht j y x).summable
    (weightsZ_first m ht j y x).summable).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,weightsZ_slope hm ht hy hu,weightsZ,Int.cast_add,
    add_sub_cancel_right]
  dsimp only
  split_ifs <;> first | omega | ring

theorem tailZ_eq (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) (x : ℝ) :
    tailZ j (coeff m t y) x = stein (weightsZ j (coeff m t y) x) :=
  (tailZ_sum hm ht hy hu j x).tsum_eq

theorem tailZ_scale (j : ℤ) (a : Coeff) (x : ℝ) {r : ℝ} (hr : r ≠ 0) :
    tailZ j (r • a) x = tailZ j a x := by
  unfold tailZ
  exact tsum_congr fun k => by
    simp only [h_scale a x hr,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hr]

theorem weightsZ_period (m : ℕ) (ht : 0 < t) (j : ℤ) (y x : ℝ) :
    weightsZ (j+↑(m+1:ℕ)) (coeff m t y) (x+2*t) = weightsZ j (coeff m t y) x := by
  funext k
  rw [weightsZ,weightsZ,← add_assoc]
  conv => rhs; rw [SlopeLimit.period m ht y (k+j),SlopeLimit.period m ht y j]
  rw [mul_div_mul_comm,← exp_sub,mul_right_comm,← exp_add]
  push_cast
  rw [show (2*((k:ℝ)+j+y)+(m+1))*t-(2*(j+y)+(m+1))*t+k*x = k*(x+2*t) by ring]
  ring

theorem tailZ_period (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) (x : ℝ) :
    tailZ (j+↑(m+1:ℕ)) (coeff m t y) (x+2*t) = tailZ j (coeff m t y) x := by
  rw [tailZ_eq hm ht hy hu,tailZ_eq hm ht hy hu,weightsZ_period m ht]

end Edge

end
end HeatKernel.FirstFoot
