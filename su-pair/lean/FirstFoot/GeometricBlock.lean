/-
Matrix products on a two-coordinate block. Both orthogonal
off-diagonal directions are included by taking c = 1 and c = i.
-/
import FirstFoot.GeometricJet
import Mathlib.Data.Matrix.Basis

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Matrix

variable {i j : Fin n}

def off (i j : Fin n) (a b : ℂ) : Mat n := Matrix.single i j a + Matrix.single j i b

def diagPair (i j : Fin n) (a b : ℂ) : Mat n := Matrix.single i i a + Matrix.single j j b

def rotation (i j : Fin n) (c : ℂ) : Mat n := off i j c (-conj c)

theorem off_skew (i j : Fin n) (c : ℂ) : star (rotation i j c) = -rotation i j c := by
  simp only [rotation,off,star_add,star_eq_conjTranspose,conjTranspose_single,Complex.star_def,
    map_neg,starRingEnd_self_apply]
  simp only [← Matrix.single_neg]
  abel

theorem point_left (u : Vec n) (i j : Fin n) (a : ℂ) :
    point u * Matrix.single i j a = Matrix.single i j (zeta (u i)*a) := by
  ext s t : 1
  rw [point,Matrix.diagonal_mul,Function.comp_apply,Matrix.single_apply,Matrix.single_apply,
    zeta_phase]
  split
  · next h => rw [h.1]
  rw [mul_zero]

theorem point_right (u : Vec n) (i j : Fin n) (a : ℂ) :
    Matrix.single i j a * point u = Matrix.single i j (a*zeta (u j)) := by
  ext s t : 1
  rw [point,Matrix.mul_diagonal,Function.comp_apply,Matrix.single_apply,Matrix.single_apply,
    zeta_phase]
  split
  · next h => rw [h.2]
  rw [zero_mul]

theorem off_left (u : Vec n) (i j : Fin n) (a b : ℂ) :
    point u * off i j a b = off i j (zeta (u i)*a) (zeta (u j)*b) := by
  rw [off,mul_add,point_left,point_left,off]

theorem off_right (u : Vec n) (i j : Fin n) (a b : ℂ) :
    off i j a b * point u = off i j (a*zeta (u j)) (b*zeta (u i)) := by
  rw [off,add_mul,point_right,point_right,off]

theorem off_product (h : i ≠ j) (a b c d : ℂ) :
    off i j a b * off i j c d = diagPair i j (a*d) (b*c) := by
  simp only [off,diagPair,add_mul,mul_add,Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ h,Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    add_zero,zero_add]
  exact add_comm _ _

theorem off_sub (i j : Fin n) (a b c d : ℂ) :
    off i j a b - off i j c d = off i j (a-c) (b-d) := by
  simp only [off,sub_eq_add_neg,Matrix.single_add,← Matrix.single_neg]
  abel

theorem diag_sub (i j : Fin n) (a b c d : ℂ) :
    diagPair i j a b - diagPair i j c d = diagPair i j (a-c) (b-d) := by
  simp only [diagPair,sub_eq_add_neg,Matrix.single_add,← Matrix.single_neg]
  abel

end
end HeatKernel.FirstFoot.Geometric
