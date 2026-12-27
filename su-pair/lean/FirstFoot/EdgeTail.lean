/-
The logarithmic slope and the tail in Section 1, in the original coefficient indexing.
-/
import FirstFoot.EdgeCoeff

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Edge

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t y : ℝ}

/-- The determinant evaluated at exp(x), without exp(y x). -/
def eval (a : Coeff) (x : ℝ) := ∑' k : ℤ, exp (k*x)*a k

def h (a : Coeff) (x : ℝ) := (∑' k : ℤ, k * (exp (k*x)*a k)) / eval a x

def tail (a : Coeff) (x : ℝ) :=
  ∑' k : ℤ, if k ≤ 1 then (h a x - k) * (a k/a 1) * exp ((k-1:ℝ)*x) else 0

theorem eval_pos (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (x : ℝ) :
    0 < eval (coeff m t y) x := by
  have ha (j : ℤ) : 0 < stretch x (coeff m t y) j :=
    mul_pos (exp_pos _) (coeff_pos hm ht hy hu j)
  exact (coeff_rapid m ht y x).tsum_pos (fun j => (ha j).le) 0 (ha 0)

theorem eval_eq (a : Coeff) : eval a = Wronskians.value 0 a := by
  funext x
  rw [Wronskians.value,series_real,Complex.ofReal_re,sub_zero]
  rfl

theorem h_spec {a : Coeff} (ha : Rapid a) {x : ℝ} (hx : eval a x ≠ 0) :
    HasDerivAt (fun u => log (eval a u)) (h a x) x := by
  have hd : HasDerivAt (eval a) (eval (D a) x) x := by
    rw [eval_eq,eval_eq]
    exact value_deriv ha 0 x
  apply (hd.log hx).congr_deriv
  rw [h]
  congr 1
  exact tsum_congr fun j => by rw [D]; ring

theorem weights_eq (m : ℕ) (ht : 0 < t) (y x : ℝ) (k : ℤ) :
    weights m ht y x k =
      coeff m t y (k+1)/coeff m t y 1 * exp (k*x) := by
  rw [coeff_eq m ht y,show coeff m t y 1 = middle m ht y 0 from coeff_eq m ht y 0]
  simp only [weights,Pi.smul_apply,smul_eq_mul,stretch,div_eq_mul_inv]
  ring

theorem sum_weights (m : ℕ) (ht : 0 < t) (y x : ℝ) :
    HasSum (weights m ht y x) (exp (-x) * eval (coeff m t y) x / coeff m t y 1) := by
  have hs := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr (coeff_rapid m ht y x).hasSum
  refine ((hs.mul_left (exp (-x))).div_const _).congr_fun fun k => ?_
  rw [Function.comp_apply,Equiv.coe_addRight,stretch,weights_eq,← mul_assoc,← exp_add]
  rw [Int.cast_add,Int.cast_one,show -x+((k:ℝ)+1)*x = k*x by ring]
  ring

end Edge

end
end HeatKernel.FirstFoot
