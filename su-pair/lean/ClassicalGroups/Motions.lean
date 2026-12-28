/-
The determinant-one fixed subgroup of a real or quaternionic structure.
Phase rotations on a compatible frame lie in this subgroup.
-/
import ClassicalGroups.Frame

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U V : Motion E} {r e : ℕ}

@[simp] theorem motion_mul (U V : Motion E) (x : E) : (U * V) x = U (V x) := rfl
@[simp] theorem motion_one (x : E) : (1 : Motion E) x = x := rfl
@[simp] theorem motion_left (U : Motion E) (x : E) : U⁻¹ (U x) = x := U.symm_apply_apply x
@[simp] theorem motion_right (U : Motion E) (x : E) : U (U⁻¹ x) = x := U.apply_symm_apply x

@[simp] theorem det_one : determinant (1 : Motion E) = 1 := LinearMap.det_id

theorem det_mul (U V : Motion E) : determinant (U*V) = determinant U * determinant V :=
  LinearMap.det_comp U.toLinearEquiv.toLinearMap V.toLinearEquiv.toLinearMap

def group (T : Anti E) : Subgroup (Motion E) where
  carrier := {U | Respects T U ∧ determinant U = 1}
  one_mem' := ⟨fun _ => rfl,det_one⟩
  mul_mem' := by
    rintro U V ⟨hU,dU⟩ ⟨hV,dV⟩
    exact ⟨fun x => by rw [motion_mul,hV,hU,motion_mul],by rw [det_mul,dU,dV,one_mul]⟩
  inv_mem' := by
    rintro U ⟨hU,dU⟩
    constructor
    · intro x
      apply U.injective
      rw [hU, motion_right,motion_right]
    · have h := det_mul U⁻¹ U
      rw [inv_mul_cancel,det_one,dU,mul_one] at h
      exact h.symm

theorem motion_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (h : ∀ i, U (b i) = V (b i)) : U = V := by
  ext x
  rw [← b.sum_repr x]
  simp only [map_sum,map_smul,h]

theorem respects_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (h : ∀ i, U (T (b i)) = T (U (b i))) : Respects T U := by
  intro x
  have hs : x ∈ Submodule.span ℂ (Set.range b) := by
    rw [← OrthonormalBasis.coe_toBasis,Module.Basis.span_eq]
    exact Submodule.mem_top
  induction hs using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ a b => rw [T.add,map_add,map_add,T.add,a,b]
  | smul c x _ a => rw [T.smul,map_smul,map_smul,T.smul,a]

theorem Diagonal.mem {b : Frame T r e} {θ : Coord r} (h : Diagonal b U θ) : U ∈ group T := by
  constructor
  · apply respects_basis b.b
    rintro ((i|i)|i)
    · rw [b.mate,h,h,T.smul,b.mate]
      exact congrArg (· • _) (cis_neg _)
    · rw [← b.mate,T.square,map_smul, b.mate, h,h,T.smul,← b.mate,T.square]
      change T.sign • (cis (θ i) • _) = conj (cis (-(θ i))) • T.sign • _
      rw [cis_neg,starRingEnd_self_apply,smul_comm]
    · rw [b.axis,h,T.smul,b.axis]
      simp [doubled]
  · rw [det_eigen b.b _ h,Fintype.prod_sum_type,Fintype.prod_sum_type,← prod_mul_distrib]
    have he (i : Fin r) : cis (θ i) * cis (-θ i) = 1 := by rw [← cis_add,add_neg_cancel,cis_zero]
    simp only [doubled,Sum.elim_inl,Sum.elim_inr,he,cis_zero,prod_const_one,one_mul]
end Polar
end
end HeatKernel.ClassicalGroups
