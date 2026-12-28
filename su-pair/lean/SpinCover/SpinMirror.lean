/-
Conjugation by an odd Clifford generator acts on the spin double cover.
-/
import SpinCover.SpinChanges

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

def M (i : Fin n) : Op (Plane n) :=
  (mirror (e i)).toContinuousLinearEquiv.toContinuousLinearMap

theorem reflect_apply (i : Fin n) (x : Plane n) : M i x = (2*x i) • e i - x := by
  change mirror (e i) x = _
  rw [(at_e i).apply,e_get]

theorem reflect_square (i : Fin n) : M i * M i = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact Submodule.reflection_reflection (Submodule.span ℂ {e i}) x

theorem reflect_self (i : Fin n) : star (M i) = M i := by
  have hh : star (M i) * M i = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right,one_apply_eq_self]
    exact (mirror (e i)).inner_map_map _ _
  calc
    _ = star (M i) * (M i * M i) := by rw [reflect_square,mul_one]
    _ = _ := by rw [← mul_assoc,hh,one_mul]

theorem reflect_orth (i : Fin n) : Orthogonal (realForm n) (M i) :=
  ⟨by rw [reflect_self,reflect_square],by rw [reflect_self,reflect_square],
    (realForm n).twist_ext fun x => ((realForm n).twist_act _ _).trans
      ((at_e i).real_mirror x).symm⟩

theorem L_orth (i : Fin n) : Orthogonal (realStructure n) (L i) :=
  ⟨by rw [L_self,L_square],by rw [L_self,L_square],by rw [← gamma_e,gamma_twist,e_fixed]⟩

theorem L_action (i : Fin n) (x : Plane n) : L i * gamma x = gamma (M i x) * L i := by
  rw [← gamma_e]
  exact (at_e i).conj x

theorem odd_lift (i : Fin n) (g : GroupEl n) : ∃ g' : GroupEl n,
    rep (cover g') = M i * rep (cover g) * M i ∧
    rep (blade g') = L i * rep (blade g) * L i := by
  obtain ⟨a,ha⟩ := (reflect_orth i).conjugate (cover g)
  obtain ⟨b,hb⟩ := (L_orth i).conjugate (blade g)
  rw [reflect_self] at ha
  rw [L_self] at hb
  refine ⟨⟨(a,b),?_⟩,ha,hb⟩
  constructor
  · intro j
    change rep b * R j = R j * rep b
    rw [hb,mul_assoc,commuting i j,← mul_assoc, mul_assoc _ (rep (blade g)),
      regular_right,← mul_assoc,commuting, mul_assoc, mul_assoc, mul_assoc]
  intro x
  change rep b * gamma x = gamma (rep a x) * rep b
  rw [ha,hb,mul_apply_eq_comp,mul_apply_eq_comp,mul_assoc,L_action,← mul_assoc,
    mul_assoc _ (rep (blade g)),on_vectors,← mul_assoc,L_action,mul_assoc,mul_assoc,mul_assoc]
end
end HeatKernel.Spin
