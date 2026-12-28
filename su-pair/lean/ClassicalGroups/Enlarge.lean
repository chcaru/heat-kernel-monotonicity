/-
Enlarging a partial resolution by a conjugate pair or by a real
eigenline. In the latter case an occupied slot becomes a pair.
-/
import ClassicalGroups.Residual

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {T : Anti E} {U : Motion E}

namespace Packet

variable (A : Packet T U) {x : E} {z : ℂ}

theorem add_pair (hx : x ∈ A.space) (hn : x ≠ 0)
    (he : U x = z • x) (ho : ⟪x,T x⟫_ℂ = 0) :
    ∃ B : Packet T U, A.size < B.size := by
  obtain ⟨h,hp,hm⟩ := (A.free_iff _).mp hx
  have h' := A.list.free_unit h
  have hn' := unitize_norm hn
  have ho' := unitize_pair ho
  have he' := unitize_eigen he
  let B : Packet T U := {
    A with
    list := A.list.extend h' hn' ho' he'
    p_free := A.list.extend_free h' hn' ho' he' A.p_free A.p_real (inner_unitize hp)
    n_free := A.list.extend_free h' hn' ho' he' A.n_free A.n_real (inner_unitize hm) }
  refine ⟨B,?_⟩
  simp only [B,size,Pairs.extend]
  omega

theorem add_positive (hx : x ∈ A.space) (hn : ‖x‖ = 1) (ht : T x = x)
    (he : U x = x) : ∃ B : Packet T U, A.size < B.size := by
  obtain ⟨h,hp,hm⟩ := (A.free_iff _).mp hx
  rcases A.p_axis with e|hpn
  · let B : Packet T U := {
      A with
      p := x
      p_axis := Or.inr hn
      p_free := h
      p_real := ht
      adj := hm
      p_action := he }
    have hne : x ≠ 0 := fun hh => by simp [hh] at hn
    refine ⟨B,?_⟩
    simp [B,size,countAxis,e,hne]
  have h' := A.list.free_unit (A.list.free_combine h A.p_free)
  have hn' := unitize_norm (combine_ne hn hp)
  have ho' := unitize_pair (combine_mate ht A.p_real hn hpn hp)
  have he' := unitize_eigen (combine_eigen (z := 1)
    (he.trans (one_smul ℂ _).symm) (A.p_action.trans (one_smul ℂ _).symm))
  have hf : ⟪unitize (combine x A.p),A.n⟫_ℂ = 0 := by
    apply inner_unitize
    rw [combine,inner_add_left,hm,inner_smul_left,A.adj,mul_zero,add_zero]
  let B : Packet T U := {
    A with
    list := A.list.extend h' hn' ho' he'
    p := 0
    p_axis := Or.inl rfl
    p_real := T.zero
    p_action := map_zero _
    p_free := Pairs.free_zero _
    n_free := A.list.extend_free h' hn' ho' he' A.n_free A.n_real hf
    adj := by simp }
  refine ⟨B,?_⟩
  have hb := axis_bound A.p
  simp only [B,size,Pairs.extend]
  omega

theorem add_negative (hx : x ∈ A.space) (hn : ‖x‖ = 1) (ht : T x = x)
    (he : U x = -x) : ∃ B : Packet T U, A.size < B.size := by
  obtain ⟨h,hp,hm⟩ := (A.free_iff _).mp hx
  rcases A.n_axis with e|hmn
  · let B : Packet T U := {
      A with
      n := x
      n_axis := Or.inr hn
      n_free := h
      n_real := ht
      adj := inner_eq_zero_symm.mp hp
      n_action := he }
    have hne : x ≠ 0 := fun hh => by simp [hh] at hn
    refine ⟨B,?_⟩
    simp [B,size,countAxis,e,hne]
  have h' := A.list.free_unit (A.list.free_combine h A.n_free)
  have hn' := unitize_norm (combine_ne hn hm)
  have ho' := unitize_pair (combine_mate ht A.n_real hn hmn hm)
  have he' := unitize_eigen (combine_eigen (z := -1)
    (he.trans (neg_one_smul ℂ _).symm) (A.n_action.trans (neg_one_smul ℂ _).symm))
  have hf : ⟪unitize (combine x A.n),A.p⟫_ℂ = 0 := by
    apply inner_unitize
    rw [combine,inner_add_left,hp,inner_smul_left,inner_eq_zero_symm.mp A.adj,mul_zero,add_zero]
  let B : Packet T U := {
    A with
    list := A.list.extend h' hn' ho' he'
    n := 0
    n_axis := Or.inl rfl
    n_real := T.zero
    n_action := by simp
    n_free := Pairs.free_zero _
    p_free := A.list.extend_free h' hn' ho' he' A.p_free A.p_real hf
    adj := by simp }
  refine ⟨B,?_⟩
  have hb := axis_bound A.n
  simp only [B,size,Pairs.extend]
  omega

end Packet
end Polar
end
end HeatKernel.ClassicalGroups
