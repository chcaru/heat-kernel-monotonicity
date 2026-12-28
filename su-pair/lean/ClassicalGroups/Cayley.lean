/-
The involutive Cayley transform on an open set of complex operators.
-/
import ClassicalGroups.Antipode

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def cay (A : Op E) := Ring.inverse (1+A) * (1-A)

def Domain (A : Op E) : Prop := IsUnit (1+A)

variable {A B : Op E}

theorem domain_one : Domain (1 : Op E) := by
  refine isUnit_iff_exists.mpr ⟨(1/2:ℂ) • (1 : Op E),?_,?_⟩ <;>
    simp only [smul_mul_assoc,mul_smul_comm,mul_one,one_mul] <;> module

theorem domain_zero : Domain (0 : Op E) := by simp [Domain]

@[simp] theorem cay_one : cay (1 : Op E) = 0 := by simp [cay]

@[simp] theorem cay_zero : cay (0 : Op E) = 1 := by simp [cay,Ring.inverse_one]

theorem Domain.right (ha : Domain A) : (1+A) * cay A = 1-A :=
  Ring.mul_inverse_cancel_left _ _ ha

theorem Domain.left (ha : Domain A) : cay A * (1+A) = 1-A := by
  apply IsUnit.mul_left_cancel ha
  rw [← mul_assoc,ha.right]
  noncomm_ring

theorem Domain.image (ha : Domain A) : Domain (cay A) := by
  have he : 1 + cay A = Ring.inverse (1+A) * (1+1) := by
    apply IsUnit.mul_left_cancel ha
    rw [mul_add,mul_one,ha.right,Ring.mul_inverse_cancel_left _ _ ha]
    abel
  rw [Domain,he]
  exact IsUnit.mul (IsUnit.ringInverse ha) domain_one

theorem Domain.inv (ha : Domain A) : cay (cay A) = A := by
  apply IsUnit.mul_left_cancel ha.image
  rw [ha.image.right]
  have h := ha.left
  rw [mul_add,mul_one] at h
  rw [add_mul,one_mul,show cay A * A = 1 - A - cay A by rw [← h]; abel]
  abel

theorem Domain.comm (ha : Domain A) (hb : Domain B) {X : Op E} (he : A * X = X * B) :
    cay A * X = X * cay B := by
  apply IsUnit.mul_left_cancel ha
  have h : (1+A)*X = X*(1+B) := by rw [add_mul,one_mul,he,mul_add,mul_one]
  rw [← mul_assoc,ha.right,← mul_assoc,h,mul_assoc,hb.right,sub_mul,mul_sub,one_mul,mul_one,he]

variable [FiniteDimensional ℂ E]

theorem domain_open : IsOpen {A : Op E | Domain A} :=
  Units.isOpen.preimage (continuous_const.add continuous_id)

theorem Domain.smooth (ha : Domain A) : ContDiffAt ℝ ⊤ cay A := by
  have h : ContDiffAt ℝ ⊤ Ring.inverse (1+A) := contDiffAt_ringInverse ℝ (IsUnit.unit ha)
  exact (h.comp A (contDiffAt_const.add contDiffAt_id)).mul (contDiffAt_const.sub contDiffAt_id)
end Polar
end
end HeatKernel.ClassicalGroups
