/-
Skew matrices, their six independent coordinates, and the Hilbert-Schmidt form.
-/
import ClassicalGroups.PairBasis

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

def pack (z : Fin 6 → ℂ) : Mat 4 :=
  !![0, z 0, z 1, z 2; -z 0, 0, z 5, -z 4; -z 1, -z 5, 0, z 3; -z 2, z 4, -z 3, 0]

def readSix (A : Mat 4) : Fin 6 → ℂ := ![A 0 1,A 0 2,A 0 3,A 2 3,A 3 1,A 1 2]

theorem skew_pack (z : Fin 6 → ℂ) : (pack z)ᵀ = - pack z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.tail_cons]

theorem left_inverse (z : Fin 6 → ℂ) : readSix (pack z) = z := by
  funext i
  fin_cases i <;> rfl

theorem right_inverse (h : Aᵀ = -A) : pack (readSix A) = A := by
  have he (i j) : -A i j = A j i :=
    congrArg (fun X : Mat 4 => X i j) h.symm
  have hz (i) : A i i = 0 := by
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [two_mul,mul_zero,← neg_eq_iff_add_eq_zero]
    exact he i i
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hz _).symm | exact he _ _

theorem pack_inj : Function.Injective pack := Function.LeftInverse.injective left_inverse

def extPlane (x : Space) : Mat 4 := pack (c x)

theorem plane_inj : Function.Injective extPlane := fun _ _ h =>
  basis.repr.injective (WithLp.ofLp_injective _ (pack_inj h))

theorem plane_add (x y : Space) : extPlane (x+y) = extPlane x + extPlane y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extPlane,pack,c_add,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.tail_cons,add_comm]

theorem plane_smul (a : ℂ) (x : Space) : extPlane (a • x) = a • extPlane x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [extPlane,pack,c_smul,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.tail_cons]

theorem plane_trace (x y : Space) :
    Matrix.trace (star (extPlane x) * extPlane y) = 2 * ⟪x,y⟫_ℂ := by
  simp [c_inner,sum_six,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.star_apply,
    Fin.sum_univ_four,extPlane,pack,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.tail_cons]
  ring
end
end HeatKernel.FirstFoot.Cover
