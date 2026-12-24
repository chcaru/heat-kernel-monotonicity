/-
Reindex the differentiated lower tail, keeping the original normalizing coefficient.
-/
import FirstFoot.EdgeTail

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

theorem sum_weighted (m : ℕ) (ht : 0 < t) (y x : ℝ) :
    HasSum (D (weights m ht y x))
      (exp (-x) * eval (D (coeff m t y)) x / coeff m t y 1 -
        exp (-x) * eval (coeff m t y) x / coeff m t y 1) := by
  have hs := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr
    (rapid_D (coeff_rapid m ht y) x).hasSum
  refine (((hs.mul_left (exp (-x))).div_const _).sub (sum_weights m ht y x)).congr_fun
    fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,stretch,D,D,weights_eq,← mul_assoc (exp (-x)),← exp_add,
    Int.cast_add,Int.cast_one,show -x+((k:ℝ)+1)*x = k*x by ring]
  ring

theorem slope_eq (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    slope (weights m ht y x) = h (coeff m t y) x - 1 := by
  have hn := (eval_pos hm ht hy hu x).ne'
  have hc := (coeff_pos hm ht hy hu 1).ne'
  have he : h (coeff m t y) x = eval (D (coeff m t y)) x / eval (coeff m t y) x := by
    rw [h]
    congr 1
    exact tsum_congr fun j => by rw [D]; ring
  unfold Laurent.slope totalSum
  rw [(sum_weighted m ht y x).tsum_eq,
    (sum_weights m ht y x).tsum_eq,he]
  field_simp

theorem tail_sum (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    HasSum (fun k : ℤ => if k ≤ 1 then (h (coeff m t y) x - k) *
      (coeff m t y k / coeff m t y 1) * exp ((k-1:ℝ)*x) else 0)
      (stein (weights m ht y x)) := by
  apply (Equiv.addRight (1:ℤ)).hasSum_iff.mp
  refine (stein_formula (sum_weights m ht y x).summable
    (sum_weighted m ht y x).summable).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,slope_eq hm ht hy hu,weights_eq]
  simp only [Int.cast_add,Int.cast_one,add_sub_cancel_right]
  split_ifs <;> first | omega | ring

theorem tail_eq (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    tail (coeff m t y) x = stein (weights m ht y x) :=
  (tail_sum hm ht hy hu x).tsum_eq

end Edge

end
end HeatKernel.FirstFoot
