/-
Interpolation on all n centered frequencies of the ordinary determinant.
-/
import FirstFoot.SlopeDet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {n : ℕ}

def nodes (n : ℕ) := (Matrix.vandermonde (fun j : Fin n => -xi (n-1) j.val)).transpose

theorem nodes_unit (n : ℕ) : IsUnit (nodes n).det := by
  rw [isUnit_iff_ne_zero,nodes,Matrix.det_transpose,Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  exact Fin.ext (Int.ofNat_injective (xi_injective (n-1) (neg_injective h)))

def inverse (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (nodes n)⁻¹ i j.rev

def isolate (i : Fin n) (l : ℤ) :=
  ∑ k : Fin n, inverse n i k * (-xi (n-1) l)^consecutive n k

theorem isolate_eval (i j : Fin n) :
    isolate i j.val = if i = j then 1 else 0 := by
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
    ((nodes n).nonsing_inv_mul (nodes_unit n))
  change ((nodes n)⁻¹ * nodes n) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j at he
  rw [Matrix.one_apply,Matrix.mul_apply] at he
  rw [← he,isolate,← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun k => (nodes n)⁻¹ i k * nodes n k j)]
  refine sum_congr rfl fun k _ => ?_
  simp only [inverse,Matrix.of_apply,Fin.revPerm_apply,nodes,Matrix.transpose_apply,
    Matrix.vandermonde_apply,Fin.val_rev]
  rw [show consecutive n k = n-(k.val+1) by unfold consecutive; omega]

theorem inverse_nonzero (n : ℕ) : (inverse n).det ≠ 0 := by
  let V := Matrix.of fun k (j : Fin n) => (-xi (n-1) j.val)^consecutive n k
  apply Matrix.det_ne_zero_of_right_inverse (B := V)
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact isolate_eval i j

end SlopeLimit

end
end HeatKernel.FirstFoot
