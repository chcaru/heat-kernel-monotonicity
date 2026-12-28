/-
The two lifts of the antipode are the central quarter-turn and its inverse.
-/
import ClassicalGroups.CoverMetric
import ClassicalGroups.FourLabels

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

abbrev quarter := Transitions.scalar (0 : Fin 4) 1

theorem quarter_val : quarter.val = Complex.I • (1 : Mat 4) := by
  rw [quarter,Transitions.scalar_eq,Transitions.fourth_root]

theorem quarter_sq : quarter * quarter = minus := by
  apply Subtype.ext
  change quarter.val * quarter.val = -(1 : Mat 4)
  rw [quarter_val,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,Complex.I_mul_I,neg_one_smul]

theorem antipodal : rep (project quarter) = -1 := by
  apply ContinuousLinearMap.ext
  intro x
  change action quarter x = -x
  apply plane_inj
  rw [action_plane,quarter_val,Matrix.transpose_smul,Matrix.transpose_one,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_one,one_mul,smul_smul,Complex.I_mul_I,
    ← neg_one_smul ℂ x,plane_smul]

theorem antipodal_fiber (A : SU 4) :
    rep (project A) = -1 ↔ A = quarter ∨ A = quarter⁻¹ := by
  have hm : minus * quarter = quarter⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc,quarter_sq]
    apply Subtype.ext
    change (-(1:Mat 4)) * -1 = 1
    simp
  rw [← antipodal,rep_injective.eq_iff,← mul_inv_eq_one,← map_inv,← map_mul,kernel_pair,
    mul_inv_eq_one,mul_inv_eq_iff_eq_mul,hm]

theorem distinct_lifts : quarter ≠ quarter⁻¹ := by
  intro he
  have hs := quarter_sq
  nth_rw 1 [he] at hs
  exact minus_ne (hs.symm.trans (inv_mul_cancel _))
end
end HeatKernel.FirstFoot.Cover
