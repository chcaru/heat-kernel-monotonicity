/-
The continuous exterior-square homomorphism into the group in the decrease theorem.
-/
import ClassicalGroups.PairAngles

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

theorem orientation (P : SU 4) : determinant (action P) = 1 := by
  obtain ⟨B,h⟩ := MetricHeat.coordinates_exist (by decide : 0 < 4)
  obtain ⟨u,⟨hz,U,hu⟩,_⟩ := CommonRay.intrinsic (by decide) h 1 P
  rw [inv_one,one_mul] at hu
  rw [det_eigen (rotated U) _ (spectral U hu)]
  simp only [cis,← Complex.exp_sum,← sum_mul,← Complex.ofReal_sum,sum_paired hz,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero]

def project : SU 4 →* Ortho where
  toFun P := ⟨action P,action_real P,orientation P⟩
  map_one' := by
    apply Subtype.ext
    apply Polar.motion_eq basis
    exact fun i => action_one _
  map_mul' A B := by
    apply Subtype.ext
    apply Polar.motion_eq basis
    exact fun i => action_mul A B _

theorem project_apply (A : SU 4) (x : Space) : (project A).val x = action A x := rfl

theorem project_cont : Continuous project :=
  rep_embedding.isInducing.continuous_iff.mpr (continuous_clm_apply.mpr action_cont)

theorem negative (A : SU 4) (h : A.val = -1) : project A = 1 := by
  apply Subtype.ext
  apply Polar.motion_eq basis
  intro i
  change action A _ = _
  apply plane_inj
  rw [action_plane,h,Matrix.transpose_neg,Matrix.transpose_one,neg_mul,mul_neg,
    one_mul,mul_one,neg_neg]
  rfl
end
end HeatKernel.FirstFoot.Cover
