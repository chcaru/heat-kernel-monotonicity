/-
Interpolation in spatial order separates n consecutive dual frequencies.
-/
import FirstFoot.DualDet
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ}

theorem xi_injective (n : ℕ) : Function.Injective (xi n) := by
  intro i j h
  have hp : (2:ℂ)*π*I ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne')) Complex.I_ne_zero
  have he := Complex.ofReal_injective (mul_left_cancel₀ hp h)
  unfold freq at he
  exact_mod_cast sub_left_inj.mp he

def basis (n : ℕ) := (Matrix.vandermonde (fun j : Fin n => -xi n j.val)).transpose

theorem basis_unit (n : ℕ) : IsUnit (basis n).det := by
  rw [isUnit_iff_ne_zero,basis,Matrix.det_transpose,Matrix.det_vandermonde_ne_zero_iff]
  intro i j h
  exact Fin.ext (Int.ofNat_injective (xi_injective n (neg_injective h)))

def mix (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (basis n)⁻¹ i j.rev

def cardinal (i : Fin n) (l : ℤ) :=
  ∑ k : Fin n, mix n i k * (-xi n l)^consecutive n k

theorem cardinal_eval (i j : Fin n) :
    cardinal i j.val = if i = j then 1 else 0 := by
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
    ((basis n).nonsing_inv_mul (basis_unit n))
  change ((basis n)⁻¹ * basis n) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j at he
  rw [Matrix.one_apply,Matrix.mul_apply] at he
  rw [← he,cardinal,← Equiv.sum_comp (Fin.revPerm (n := n))
    (fun k => (basis n)⁻¹ i k * basis n k j)]
  refine sum_congr rfl fun k _ => ?_
  simp only [mix,Matrix.of_apply,Fin.revPerm_apply,basis,Matrix.transpose_apply,
    Matrix.vandermonde_apply,Fin.val_rev]
  rw [show consecutive n k = n-(k.val+1) by unfold consecutive; omega]

theorem mix_nonzero (n : ℕ) : (mix n).det ≠ 0 := by
  let V := Matrix.of fun k (j : Fin n) => (-xi n j.val)^consecutive n k
  apply Matrix.det_ne_zero_of_right_inverse (B := V)
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact cardinal_eval i j

end DualHeat

end
end HeatKernel.FirstFoot
