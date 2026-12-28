/-
The real or quaternionic structure gives a conjugate-linear involution
on operators. Its composite with adjunction is a linear transpose.
-/
import ClassicalGroups.Operators

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open InnerProductSpace

namespace Anti

variable (T : Anti E)

def equiv : E ≃ₗᵢ⋆[ℂ] E where
  toFun := T.act
  invFun x := T.sign • T x
  left_inv x := by
    dsimp only
    rw [T.square,smul_smul]
    rcases T.parity with h|h <;> simp [h]
  right_inv x := by
    rw [T.smul,T.square,smul_smul]
    rcases T.parity with h|h <;> simp [h]
  map_add' := T.add
  map_smul' := T.smul
  norm_map' := T.norm_eq

theorem onto (x : E) : ∃ y, T y = x := T.equiv.surjective x

def twist (A : Op E) : Op E :=
  T.equiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp T.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] theorem twist_act (A : Op E) (x : E) : T.twist A (T x) = T (A x) := by
  change T (A (T.equiv.symm (T.equiv x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem twist_ext {A B : Op E} (h : ∀ x : E, A (T x) = B (T x)) : A = B := by
  ext x
  obtain ⟨y,rfl⟩ := T.onto x
  exact h y

@[simp] theorem twist_twist (A : Op E) : T.twist (T.twist A) = A := by
  apply T.twist_ext
  intro x
  obtain ⟨y,rfl⟩ := T.onto x
  rw [twist_act,twist_act,T.square,T.square,map_smul]

@[simp] theorem twist_mul (A B : Op E) : T.twist (A * B) = T.twist A * T.twist B := by
  apply T.twist_ext
  intro x
  simp [mul_apply_eq_comp]

@[simp] theorem twist_one : T.twist 1 = 1 := T.twist_ext (fun x => T.twist_act 1 x)

@[simp] theorem twist_smul (c : ℂ) (A : Op E) : T.twist (c • A) = conj c • T.twist A := by
  apply T.twist_ext
  intro x
  simp [T.smul]

def twistMap : Op E →ₗ⋆[ℂ] Op E where
  toFun := T.twist
  map_add' A B := T.twist_ext fun x => by simp [T.add]
  map_smul' := T.twist_smul

@[simp] theorem twist_add (A B : Op E) : T.twist (A+B) = T.twist A + T.twist B :=
  T.twistMap.map_add _ _

@[simp] theorem twist_sub (A B : Op E) : T.twist (A-B) = T.twist A - T.twist B :=
  T.twistMap.map_sub _ _

@[simp] theorem twist_neg (A : Op E) : T.twist (-A) = -T.twist A :=
  T.twistMap.map_neg _

@[simp] theorem twist_real (c : ℝ) (A : Op E) : T.twist (c • A) = c • T.twist A := by
  apply T.twist_ext
  intro x
  simp [T.real_smul]

@[simp] theorem twist_rank (x y : E) :
    T.twist (rankOne ℂ x y) = rankOne ℂ (T x) (T y) := by
  apply T.twist_ext
  intro z
  simp only [twist_act,rankOne_apply,T.smul,T.form]
end Anti

end Polar
end
end HeatKernel.ClassicalGroups
