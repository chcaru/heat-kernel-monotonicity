/-
Expansion of a rectangular Gram determinant before collecting the maximal minors.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Real.Basic

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {n : Type} [Fintype n] {k : ℕ}

theorem columns (A B : Matrix n (Fin k) ℝ) :
    (Aᵀ * B).det =
      ∑ f : Fin k → n, (A.submatrix f id).det * ∏ j, B (f j) j := by
  simp only [det_apply', mul_apply, transpose_apply, submatrix_apply, id,
    Fintype.prod_sum (κ := fun _ => n), Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun σ => ?_
  simp only [prod_mul_distrib, mul_assoc, Equiv.inv_apply, map_inv, Int.units_inv_eq_self]
  rw [← Equiv.prod_comp (σ⁻¹) (fun i => A (f i) (σ i))]
  simp

end
end PolarHeat.Grassmann
