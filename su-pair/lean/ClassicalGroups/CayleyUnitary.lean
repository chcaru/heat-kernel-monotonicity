/-
Cayley charts respect the real or quaternionic structure and orientation.
-/
import ClassicalGroups.Cayley

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {A B : Op E} {T : Anti E}

theorem Domain.starred (ha : Domain A) : Domain (star A) := by
  simpa only [Domain,star_add,star_one] using IsUnit.star ha

theorem Domain.cay_star (ha : Domain A) : cay (star A) = star (cay A) := by
  have h := congrArg star ha.left
  apply IsUnit.mul_left_cancel ha.starred
  simpa only [ha.starred.right,star_mul,star_add,star_sub,star_one] using h.symm

omit [FiniteDimensional ℂ E] in
theorem Domain.cay_twist (ha : Domain A) (he : T.twist A = A) : T.twist (cay A) = cay A := by
  apply IsUnit.mul_left_cancel ha
  have h := congrArg T.twist ha.right
  rw [ha.right]
  simpa only [T.twist_mul,T.twist_add,T.twist_sub,T.twist_one,he] using h

omit [FiniteDimensional ℂ E] in
theorem Domain.neg_iff (ha : Domain A) (hb : Domain B) : cay A = -cay B ↔ A * B = 1 := by
  rw [← add_eq_zero_iff_eq_neg,← (IsUnit.mul_right_inj ha),mul_zero,
    ← (IsUnit.mul_left_inj hb),zero_mul,mul_add (1+A) (cay A),ha.right,add_mul,
    mul_assoc (1+A),hb.left]
  have h : (1-A) * (1+B) + (1+A) * (1-B) = (2:ℂ) • (1-A*B) := by
    rw [two_smul]; noncomm_ring
  rw [h,smul_eq_zero,sub_eq_zero,eq_comm (a := (1:Op E))]
  simp

theorem Domain.lie (ha : Domain A) (h : A ∈ Set.range (rep (T := T))) :
    cay A ∈ T.lie := by
  obtain ⟨P,rfl⟩ := h
  exact ⟨by rw [← ha.cay_star,ha.starred.neg_iff ha,rep_left],ha.cay_twist (rep_fixed _)⟩

theorem Domain.group_mem (ha : Domain A) (h : A ∈ T.lie) :
    cay A ∈ Set.range (rep (T := T)) := by
  have hu : star (cay A) * cay A = 1 := by
    rw [← ha.cay_star,← ha.starred.image.neg_iff ha.image,ha.starred.inv,ha.inv,Anti.skew h]
  have hu' : cay A * star (cay A) = 1 := by
    rw [← ha.cay_star,← ha.image.neg_iff ha.starred.image,ha.starred.inv,ha.inv,Anti.skew h,neg_neg]
  obtain ⟨U,hU⟩ := of_unitary hu hu'
  have ht : Respects T U := by
    intro x
    rw [hU,hU,← T.twist_act,ha.cay_twist (Anti.fixed h)]
  obtain ⟨D,hd⟩ := Packet.full ht
  have hn : D.n = 0 := by
    have hh : (1+cay A) D.n = 0 := by
      rw [_root_.add_apply,one_apply_eq_self,← hU,D.n_action,add_neg_cancel]
    have h' := congrArg (fun B : Op E => B D.n)
      (Ring.inverse_mul_cancel _ (show IsUnit (1+cay A) from ha.image))
    simpa only [mul_apply_eq_comp,hh,map_zero,one_apply_eq_self] using h'.symm
  have he : determinant U = 1 := by rw [D.det ht hd,hn]; simp [countAxis]
  exact ⟨⟨U,ht,he⟩,ContinuousLinearMap.ext hU⟩
end Polar
end
end HeatKernel.ClassicalGroups
