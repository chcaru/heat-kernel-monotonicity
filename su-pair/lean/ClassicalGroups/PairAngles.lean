/-
The six diagonal weights of the exterior square and their trace norm.
-/
import ClassicalGroups.Hodge

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

def lo (i : Fin 6) : Fin 4 := ![0,0,0,2,3,1] i
def hi (i : Fin 6) : Fin 4 := ![1,2,3,3,1,2] i
def paired (u : Fin 4 → ℝ) (i : Fin 6) := 2*π*(u (lo i) + u (hi i))

theorem read_eq (A : Mat 4) (i : Fin 6) :
    readSix A i = A (lo i) (hi i) := by fin_cases i <;> rfl

theorem read_congr (x y : Space) (h : readSix (extPlane x) = readSix (extPlane y)) : x=y := by
  apply plane_inj
  rw [extPlane,extPlane]
  exact congrArg pack ((left_inverse _).symm.trans (h.trans (left_inverse _)))

theorem phase_pair (u : Fin 4 → ℝ) (i : Fin 6) :
    cis (paired u i) = Turns.phase (u (lo i)) * Turns.phase (u (hi i)) := by
  rw [Turns.phase,Turns.phase,← Complex.exp_add,cis,paired]
  push_cast
  congr 1
  ring

theorem wedge_point (u : Fin 4 → ℝ) (i : Fin 6) :
    wedge (Turns.point u) (basis i) = cis (paired u i) • basis i := by
  apply read_congr
  rw [wedge_eq,plane_smul,Turns.point,Matrix.diagonal_transpose]
  funext j
  rw [read_eq,read_eq,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,
    ← read_eq (extPlane (basis i)) j,extPlane,left_inverse,c_basis,phase_pair]
  by_cases h : j = i
  · simp [h]
  simp [h]

def rotated (U : unitary (Mat 4)) := basis.map (induced U.val U.property)

theorem spectral {P : SU 4} (U : unitary (Mat 4)) {u : Fin 4 → ℝ}
    (he : P.val * U.val = U.val * Turns.point u) (i : Fin 6) :
    action P (rotated U i) = cis (paired u i) • rotated U i := by
  rw [rotated,OrthonormalBasis.map_apply,action,induced_apply,induced_apply,
    ← wedge_mul,he,wedge_mul,wedge_point]
  exact map_smul (wedgeL U.val) _ _

theorem sum_paired {u : Fin 4 → ℝ} (h : ∑ i, u i = 0) : ∑ i, paired u i = 0 := by
  rw [Fin.sum_univ_four] at h
  rw [sum_six]
  change 2*π*(u 0+u 1)+2*π*(u 0+u 2)+2*π*(u 0+u 3)+2*π*(u 2+u 3)+2*π*(u 3+u 1)+2*π*(u 1+u 2) = 0
  linear_combination 6*π*h

theorem square_paired {u : Fin 4 → ℝ} (h : ∑ i, u i = 0) :
    ∑ i, (paired u i)^2 = 2*cost (generator u) := by
  rw [sum_six,square_cost,Fin.sum_univ_four]
  rw [Fin.sum_univ_four] at h
  change (2*π*(u 0+u 1))^2+(2*π*(u 0+u 2))^2+(2*π*(u 0+u 3))^2+(2*π*(u 2+u 3))^2+(2*π*(u 3+u 1))^2+(2*π*(u 1+u 2))^2 = _
  linear_combination (2*π)^2*(u 0+u 1+u 2+u 3)*h
end
end HeatKernel.FirstFoot.Cover
