/-
An arbitrary integer reference exponent. The weight at zero is one for any interior turn.
-/
import FirstFoot.OpenClassification

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {j k : ℤ} {t y : ℝ}

def weightsZ (j : ℤ) (a : Coeff) (x : ℝ) (k : ℤ) :=
  a (k+j)/a j * exp (k*x)

def tailZ (j : ℤ) (a : Coeff) (x : ℝ) :=
  ∑' k : ℤ, if k ≤ j then (h a x - k) * (a k/a j) * exp ((k-j:ℝ)*x) else 0

theorem weightsZ_sum (m : ℕ) (ht : 0 < t) (j : ℤ) (y x : ℝ) :
    HasSum (weightsZ j (coeff m t y) x)
      (exp (-↑j*x) * eval (coeff m t y) x / coeff m t y j) := by
  have hs := (Equiv.addRight j).hasSum_iff.mpr (coeff_rapid m ht y x).hasSum
  refine ((hs.mul_left (exp (-↑j*x))).div_const _).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,stretch,weightsZ,← mul_assoc,← exp_add,Int.cast_add,
    show -(j:ℝ)*x+(k+j:ℝ)*x = k*x by ring]
  ring

theorem weightsZ_first (m : ℕ) (ht : 0 < t) (j : ℤ) (y x : ℝ) :
    HasSum (D (weightsZ j (coeff m t y) x))
      (exp (-↑j*x) * eval (D (coeff m t y)) x / coeff m t y j -
        j*(exp (-↑j*x) * eval (coeff m t y) x / coeff m t y j)) := by
  have hs := (Equiv.addRight j).hasSum_iff.mpr (rapid_D (coeff_rapid m ht y) x).hasSum
  refine (((hs.mul_left (exp (-↑j*x))).div_const _).sub
    ((weightsZ_sum m ht j y x).mul_left _)).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,stretch,D,D,weightsZ,
    ← mul_assoc (exp (-↑j*x)),← exp_add,Int.cast_add,show -(j:ℝ)*x+(k+j:ℝ)*x = k*x by ring]
  ring

theorem weightsZ_slope (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (j : ℤ) (x : ℝ) :
    Laurent.slope (weightsZ j (coeff m t y) x) = h (coeff m t y) x - j := by
  have hn := (eval_pos hm ht hy hu x).ne'
  have hc := (coeff_pos hm ht hy hu j).ne'
  have he : h (coeff m t y) x = eval (D (coeff m t y)) x / eval (coeff m t y) x := by
    rw [h]
    congr 1
    exact tsum_congr fun k => by rw [D]; ring
  unfold Laurent.slope totalSum
  rw [(weightsZ_first m ht j y x).tsum_eq,(weightsZ_sum m ht j y x).tsum_eq,he]
  field_simp

end Edge

end
end HeatKernel.FirstFoot
