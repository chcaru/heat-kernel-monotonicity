/-
Two reflections on the real six-space lifted by the corresponding skew matrices.
-/
import ClassicalGroups.RealBlade

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

variable {u v w : Space}

structure UnitRoot (u : Space) : Prop where
  fixed : T u = u
  norm : ⟪u,u⟫_ℂ = 2

def mirror (u v : Space) := v - ⟪u,v⟫_ℂ • u

theorem mirror_real (hu : T u = u) (hv : T v = v) : T (mirror u v) = mirror u v :=
  fixed_sub hv (by rw [T.smul,fixed_pair hu hv,hu])

theorem UnitRoot.pf_one (hu : UnitRoot u) : pf u = 1 := by
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [← pf_square,hu.fixed,hu.norm,mul_one]

def rootSU (hu : UnitRoot u) : SU 4 :=
  ⟨extPlane u,mem_specialUnitaryGroup_iff.mpr
    ⟨mem_unitaryGroup_iff.mpr (by rw [real_square hu.fixed,hu.pf_one,one_smul]),
      by rw [pf_det,hu.pf_one,one_pow]⟩⟩

theorem skew_star (u : Space) : (star (extPlane u))ᵀ = -star (extPlane u) := by
  have hh : (star (extPlane u))ᵀ = star ((extPlane u)ᵀ) := by ext; rfl
  rw [hh,eq_minus,star_neg]

theorem ext_sub (u v : Space) : extPlane (u-v) = extPlane u - extPlane v := by
  apply add_right_cancel (b := extPlane v)
  rw [← plane_add,sub_add_cancel,sub_add_cancel]

theorem sandwich (hu : UnitRoot u) (hv : T v = v) :
    extPlane u * star (extPlane v) * extPlane u = -extPlane (mirror u v) := by
  have hh := clifford hu.fixed hv
  have hc : star (extPlane u) * extPlane u = 1 := (rootSU hu).property.1.1
  rw [eq_sub_iff_add_eq.mpr hh,sub_mul,smul_mul_assoc,one_mul,
    mul_assoc (extPlane v),hc,mul_one,mirror,ext_sub,plane_smul]
  abel

theorem two_mirrors (hu : UnitRoot u) (hv : UnitRoot v) (hw : T w = w) :
    action (rootSU hu * (rootSU hv)⁻¹) w = mirror u (mirror v w) := by
  have ht := congrArg star (sandwich hv hw)
  rw [star_mul,star_mul,star_star,star_neg,← mul_assoc] at ht
  apply plane_inj
  rw [action_plane,← neg_inj,← sandwich hu (mirror_real hv.fixed hw)]
  change -(extPlane u * star (extPlane v) * extPlane w * (extPlane u * star (extPlane v))ᵀ) = _
  rw [Matrix.transpose_mul,skew_star,eq_minus,neg_mul_neg,
    ← mul_assoc _ (star (extPlane v)),mul_assoc (extPlane u),mul_assoc (extPlane u),ht]
  simp
end
end HeatKernel.FirstFoot.Cover
