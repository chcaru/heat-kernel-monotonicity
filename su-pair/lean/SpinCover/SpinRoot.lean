/-
Unit Clifford vectors implement the reflections in real lines.
-/
import SpinCover.SpinDeck

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {u v x : Plane n}

structure UnitVector (u : Plane n) : Prop where
  fixed : realForm n u = u
  length : ‖u‖ = 1

def mirror (u : Plane n) := (Submodule.span ℂ {u}).reflection

theorem at_e (i : Fin n) : UnitVector (e i) :=
  ⟨e_fixed _,by simp [e]⟩

theorem UnitVector.apply (hu : UnitVector u) (x : Plane n) :
    mirror u x = (2*⟪u,x⟫_ℂ) • u - x := by
  rw [mirror,Submodule.reflection_singleton_apply,hu.length,RCLike.ofReal_one,
    one_pow,div_one,two_smul,two_mul,add_smul]

theorem UnitVector.real_mirror (hu : UnitVector u) : Respects (realForm n) (mirror u) := by
  intro x
  have hs (x y : Plane n) : realForm n (x-y) = realForm n x-realForm n y := by
    ext i;simp [realForm]
  have hh : ⟪u,realForm n x⟫_ℂ = conj ⟪u,x⟫_ℂ := by
    rw [← (realForm n).form u x,hu.fixed]
  rw [hu.apply,hu.apply,hs,(realForm n).smul,hu.fixed,map_mul,map_ofNat,hh]

theorem UnitVector.sq (hu : UnitVector u) : gamma u * gamma u = 1 := by
  have h := clifford u u hu.fixed
  rw [inner_self_eq_norm_sq_to_K,hu.length,RCLike.ofReal_one,one_pow,mul_one,
    ← two_smul ℂ] at h
  exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) h

theorem UnitVector.conj (hu : UnitVector u) (x : Plane n) :
    gamma u * gamma x = gamma (mirror u x) * gamma u := by
  rw [hu.apply,map_sub,map_smul,sub_mul,smul_mul_assoc,hu.sq]
  exact eq_sub_iff_add_eq.mpr (clifford u x hu.fixed)

theorem UnitVector.det (hu : UnitVector u) : determinant (mirror u) = (-1:ℂ)^(n-1) := by
  have h := norm_ne_zero_iff.mp (hu.length ▸ one_ne_zero : ‖u‖ ≠ 0)
  rw [mirror,determinant,Submodule.det_reflection]
  have hh := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {u})
  rw [finrank_euclideanSpace,Fintype.card_fin,finrank_span_singleton h] at hh
  congr 1
  omega
end
end HeatKernel.Spin
