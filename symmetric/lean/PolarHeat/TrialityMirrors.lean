/-
The sign change and the reflection normal to the half-sum are in the enlarged group.
-/
import PolarHeat.FFourSymmetries
import PolarHeat.SpinExtension

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

variable {D : Subgroup (V ≃ₗᵢ[ℝ] V)} {w : Mirror V} {A B C Z : V}

open Four ClassicalType

variable {e : Fin 4 → V}

theorem mirror_sign (h : Chart r e) :
    Has (reflections (ordered e)) (e 0) ∧ Has (reflections (ordered e)) (halfSum e) := by
  have a := initial (e 0) (e 1) (e 2) (e 3)
  refine ⟨a.1,(has_smul (by norm_num : (-2:ℝ) ≠ 0)).mp ?_⟩
  apply a.2.2.2.2.apply a.1
  rw [map_sub,map_add,map_add,flips,fixes h.quad.uv,fixes h.quad.uw,fixes h.quad.uz,
    halfSum,Fin.sum_univ_four]
  module

lemma at_half (h : Chart r e) (i) : ⟪halfSum e,e i⟫ = r/2 := by
  rw [halfSum,real_inner_smul_left,sum_inner]
  simp [h.value,h.kronecker]
  ring

lemma half_norm (h : Chart r e) : ‖halfSum e‖ ^ 2 = r := by
  rw [← real_inner_self_eq_norm_sq,show (halfSum e) = _ from rfl]
  conv_lhs => rhs; rw [halfSum]
  rw [real_inner_smul_right,inner_sum]
  simp [at_half h]
  ring

lemma half_action (h : Chart r e) (i) : reflect (halfSum e) (e i) = e i - halfSum e := by
  change (Mirror.mk (halfSum e) 0).linear _ = _
  rw [Mirror.linear_eq]
  dsimp only
  rw [half_norm h,at_half h,show 2*(r/2)/r = 1 by have := h.positive; field_simp,one_smul]
end
end PolarHeat.Enlarged
