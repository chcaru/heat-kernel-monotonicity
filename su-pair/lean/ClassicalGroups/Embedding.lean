/-
The defining representation identifies the group with a closed
subset of the ambient operator space.
-/
import ClassicalGroups.Motions
import ClassicalGroups.Transpose

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E}

def rep (P : group T) : Op E := P.val.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem rep_apply (P : group T) (x : E) : rep P x = P.val x := rfl

@[simp] theorem rep_one : rep (1 : group T) = 1 := rfl

@[simp] theorem rep_mul (P Q : group T) : rep (P * Q) = rep P * rep Q := rfl

theorem rep_injective : Function.Injective (rep (T := T)) := by
  intro P Q h
  apply Subtype.ext
  ext x
  exact DFunLike.congr_fun h x

@[simp] theorem rep_norm (P : group T) (x : E) : ‖rep P x‖ = ‖x‖ := P.val.norm_map _

@[simp] theorem rep_fixed (P : group T) : T.twist (rep P) = rep P :=
  T.twist_ext fun x => (T.twist_act _ _).trans (P.property.1 x).symm

variable [FiniteDimensional ℂ E]

@[simp] theorem rep_inv (P : group T) : rep P⁻¹ = star (rep P) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← P.val.inner_map_map y]
  change ⟪P.val y,P.val (P.val⁻¹ x)⟫_ℂ = _
  rw [motion_right,rep_apply]

@[simp] theorem rep_left (P : group T) : star (rep P) * rep P = 1 := by
  rw [← rep_inv,← rep_mul,inv_mul_cancel,rep_one]

@[simp] theorem rep_right (P : group T) : rep P * star (rep P) = 1 := by
  rw [← rep_inv,← rep_mul,mul_inv_cancel,rep_one]

@[simp] theorem rep_dual (P : group T) : T.dual (rep P) = star (rep P) := by
  rw [Anti.dual_def,T.twist_star,rep_fixed]

theorem of_unitary {A : Op E} (ha : star A * A = 1) (hb : A * star A = 1) :
    ∃ U : Motion E, ∀ x, U x = A x := by
  have he (x : E) : ‖A x‖ = ‖x‖ := by
    have hh : ⟪A x,A x⟫_ℂ = ⟪x,x⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp,ha,one_apply_eq_self]
    have hc := congrArg (RCLike.re (K := ℂ)) hh
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hc
    nlinarith [norm_nonneg x,norm_nonneg (A x)]
  let U : E →ₗᵢ[ℂ] E := ⟨A.toLinearMap,he⟩
  have hu : Function.Surjective U := fun x => ⟨star A x, DFunLike.congr_fun hb x⟩
  exact ⟨LinearIsometryEquiv.ofSurjective U hu,fun _ => rfl⟩

theorem rep_range (A : Op E) : A ∈ Set.range (rep (T := T)) ↔
    star A * A = 1 ∧ A * star A = 1 ∧ T.twist A = A ∧ LinearMap.det A.toLinearMap = 1 := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨rep_left P,rep_right P,rep_fixed P,P.property.2⟩
  rintro ⟨ha,hb,hc,hd⟩
  obtain ⟨U,hU⟩ := of_unitary ha hb
  have hf : U.toLinearEquiv.toLinearMap = A.toLinearMap := LinearMap.ext hU
  have hg : Respects T U := by
    intro x
    rw [hU,hU,← T.twist_act A x,hc]
  exact ⟨⟨U,hg,by rw [determinant,hf,hd]⟩,ContinuousLinearMap.ext hU⟩
end Polar
end
end HeatKernel.ClassicalGroups
