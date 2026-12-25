/-
Simultaneous negation of the turns and the integer lifts in the Gaussian determinant.
-/
import FirstFoot.LatSwap

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Lattice

open ThetaRows Gaussian Wronskians Laurent Contour Sampling

variable {n : ℕ}

theorem entry_neg (t b : ℝ) (r k : ℕ) :
    entry t (-b) r k = (-1:ℝ)^k * (-1:ℝ)^r * entry t b r k := by
  induction r generalizing k with
  | zero =>
    change (-b)^k * exp (-t*(-b)^2) = (-1:ℝ)^k * (-1)^0 * (b^k * exp (-t*b^2))
    rw [neg_sq,neg_eq_neg_one_mul b,mul_pow,pow_zero,mul_one,mul_assoc]
  | succ r ih =>
    simp only [entry,lowering,LinearMap.coe_mk,AddHom.coe_mk,act,zero_mul,add_zero]
    rw [ih (k-1),ih (k+1)]
    cases k <;> simp only [Nat.reduceSub,Nat.add_sub_cancel,pow_succ,pow_zero,Nat.cast_zero] <;>
      ring

def phase (r : Orders n) :=
  (∏ i, (-1:ℝ)^(r i)) * ∏ i, (-1:ℝ)^(consecutive n i)

theorem phase_ne (r : Orders n) : phase r ≠ 0 := by
  unfold phase
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num))
    (prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num))

theorem lifted_neg (r : Orders n) (t : ℝ) (u : Vec n) (v : Fin n → ℤ) :
    lifted r t (-u) (-v) = phase r * lifted r t u v := by
  let M := Matrix.of fun i j => entry t (v j+u j) (r j) (consecutive n i)
  let p := fun i => (-1:ℝ)^(consecutive n i)
  let q := fun j => (-1:ℝ)^(r j)
  have he : (Matrix.of fun i j => entry t ((-v) j+(-u) j) (r j) (consecutive n i)) =
      Matrix.of (fun i j => q j*(Matrix.of fun a b => p a*M a b) i j) := by
    ext i j
    simp only [Matrix.of_apply,Pi.neg_apply,Int.cast_neg,← neg_add,entry_neg,M,p,q]
    ring
  rw [lifted,he,Matrix.det_mul_row,Matrix.det_mul_column,phase,mul_assoc]
  rfl

end Lattice

end
end HeatKernel.FirstFoot
