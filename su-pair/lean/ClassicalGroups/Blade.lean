/-
The Pfaffian is half of the symmetric form induced by conjugation on the real six-space.
-/
import ClassicalGroups.ExteriorPlane

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

def pf (x : Space) := c x 0*c x 3 + c x 1*c x 4 + c x 2*c x 5

theorem pf_pair (x y : Space) :
    ⟪T x,y⟫_ℂ = pf (x+y) - pf x - pf y := by
  rw [c_inner,sum_six]
  simp only [c_mate,starRingEnd_self_apply,pf,c_add]
  change c x 3*c y 0+c x 4*c y 1+c x 5*c y 2+c x 0*c y 3+c x 1*c y 4+c x 2*c y 5 = _
  ring

theorem pf_square (x : Space) : ⟪T x,x⟫_ℂ = 2*pf x := by
  rw [pf_pair]
  simp only [pf,c_add]
  ring

set_option maxHeartbeats 600000 in
theorem pf_det (x : Space) : (extPlane x).det = pf x ^ 2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply,
    show (0 : Fin 4).succAbove (0 : Fin 3) = 1 from rfl,
    show (0 : Fin 4).succAbove (1 : Fin 3) = 2 from rfl,
    show (0 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (1 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (1 : Fin 4).succAbove (1 : Fin 3) = 2 from rfl,
    show (1 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (2 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (2 : Fin 4).succAbove (1 : Fin 3) = 1 from rfl,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 from rfl,
    show (3 : Fin 4).succAbove (0 : Fin 3) = 0 from rfl,
    show (3 : Fin 4).succAbove (1 : Fin 3) = 1 from rfl,
    show (3 : Fin 4).succAbove (2 : Fin 3) = 2 from rfl]
  norm_num [show (2 : Fin 3).succ = 3 from rfl,extPlane,pack,pf,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.tail_cons]
  ring

theorem eq_minus (x : Space) : (extPlane x)ᵀ = -extPlane x := skew_pack _

def unplan (A : Mat 4) := basis.repr.symm (WithLp.toLp 2 (readSix A))

theorem back (h : Aᵀ = -A) : extPlane (unplan A) = A := by
  rw [extPlane,c,unplan,basis.repr.apply_symm_apply,WithLp.ofLp_toLp,right_inverse h]

def wedge (A : Mat 4) (x : Space) := unplan (A * extPlane x * Aᵀ)

theorem wedge_eq (A : Mat 4) (x : Space) :
    extPlane (wedge A x) = A * extPlane x * Aᵀ := by
  apply back
  simp [Matrix.transpose_mul,eq_minus,mul_assoc]

def wedgeL (A : Mat 4) : Space →ₗ[ℂ] Space where
  toFun := wedge A
  map_add' x y := plane_inj (by simp [wedge_eq,plane_add,mul_add,add_mul])
  map_smul' r x := plane_inj (by simp [wedge_eq,plane_smul])

theorem wedge_mul (A B : Mat 4) (x : Space) : wedge (A*B) x = wedge A (wedge B x) := by
  apply plane_inj
  simp only [wedge_eq,Matrix.transpose_mul,mul_assoc]

theorem wedge_one (x : Space) : wedge 1 x = x := plane_inj (by rw [wedge_eq];simp)
end
end HeatKernel.FirstFoot.Cover
