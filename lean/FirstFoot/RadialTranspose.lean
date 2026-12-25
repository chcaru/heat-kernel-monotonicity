/-
The same first variation can be expanded along the turns or the derivative orders.
-/
import FirstFoot.RadialMeet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Radial

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {n : ℕ}

def swap (A : Table n) : Table n := fun i j => A j i

def change (A B : Table n) := ∑ i, det (Function.update A i (B i))

theorem swap_det (A : Table n) : det (swap A) = det A :=
  Matrix.det_transpose (Matrix.of A)

theorem linear_change (A B : Table n) :
    HasDerivAt (fun h : ℝ => det (A+h • B)) (change A B) 0 := by
  have hd (i : Fin n) : HasDerivAt (fun h : ℝ => (A+h • B) i) (B i) 0 := by
    simpa only [one_smul,Pi.add_apply,Pi.smul_apply] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const (B i)).const_add (A i))
  have he := Wronskians.differentiate (p := fun h : ℝ => A+h • B) (d := B) hd
  simpa only [zero_smul,add_zero,change] using he

theorem change_swap (A B : Table n) : change A B = change (swap A) (swap B) := by
  apply (linear_change A B).unique
  apply (linear_change (swap A) (swap B)).congr_of_eventuallyEq
  exact Eventually.of_forall fun h => (swap_det (A+h • B)).symm

theorem update_linear (p : Table n) (i : Fin n) (a b : Vec n) (u v : ℝ) :
    det (Function.update p i (u • a + v • b)) =
      u*det (Function.update p i a) + v*det (Function.update p i b) := by
  change Matrix.detRowAlternating (Function.update p i (u • a + v • b)) = _
  rw [Matrix.detRowAlternating.map_update_add,Matrix.detRowAlternating.map_update_smul,
    Matrix.detRowAlternating.map_update_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem repeated_row (p : Table n) (i j : Fin n) (he : j ≠ i) :
    det (Function.update p i (p j)) = 0 := by
  apply Matrix.det_zero_of_row_eq (i := j) (j := i) he
  change Function.update p i (p j) j = Function.update p i (p j) i
  rw [Function.update_of_ne he,Function.update_self]

end Radial

end
end HeatKernel.FirstFoot
