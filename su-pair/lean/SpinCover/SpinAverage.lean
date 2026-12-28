/-
Summing coordinate reflections acts on bivectors by n minus four.
-/
import SpinCover.SpinJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def flipVel (i : Fin n) : Tangent n →ₗ[ℝ] Tangent n := (reflection i).orth.adj

theorem flip_val (i : Fin n) (X : Tangent n) :
    (flipVel i X).val = M i * X.val * M i := by
  change M i * X.val * star (M i) = _
  rw [reflect_self]

theorem flip_twice (i : Fin n) (X : Tangent n) : flipVel i (flipVel i X) = X := by
  apply Subtype.ext
  rw [flip_val,flip_val,← mul_assoc,← mul_assoc,reflect_square,one_mul,mul_assoc,reflect_square,mul_one]

theorem flip_eval (i : Fin n) (X : Tangent n) (x : Plane n) :
    (flipVel i X).val x = X.val x - (2:ℂ) • (X.val x i • e i) -
      (2:ℂ) • X.val (x i • e i) := by
  rw [flip_val,mul_apply_eq_comp,mul_apply_eq_comp,reflect_apply,reflect_apply,
    map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,zero_diag,smul_zero,zero_sub,
    mul_neg,neg_smul,smul_smul,map_smul,smul_smul]
  abel

theorem sum_flip (X : Tangent n) : ∑ i, flipVel i X = ((n:ℝ) - 4) • X := by
  apply Subtype.ext
  rw [Submodule.coe_sum,Submodule.coe_smul_of_tower]
  apply ContinuousLinearMap.ext
  intro x
  simp only [_root_.sum_apply,flip_eval,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    ← smul_sum,← map_sum,basis_sum,smul_apply]
  rw [sub_smul,Nat.cast_smul_eq_nsmul,show (4:ℝ) = 2+2 by norm_num,add_smul,two_smul,two_smul]
  abel
end
end HeatKernel.Spin
