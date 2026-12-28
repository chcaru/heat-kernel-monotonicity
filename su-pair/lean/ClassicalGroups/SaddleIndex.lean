/-
The index is one in the full Lie algebra. This is a maximal-dimension statement.
-/
import ClassicalGroups.SaddleOrbit

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

def negativeDims (t : ℝ) (P : SU 3) : Set ℕ :=
  {d | ∃ S : Submodule ℝ (Mat 3), d = Module.finrank ℝ S ∧
    ∀ X ∈ S, Tangent X ∧ (X ≠ 0 → H t P X X < 0)}

theorem line_negative (ht : 0 < t) (hor : orbit P P0) :
    1 ∈ negativeDims t P := by
  obtain ⟨U,hU⟩ := hor
  let X := ad U B
  have hx : Tangent X := tangent_conj U tangent_B
  have hq : H t P X X < 0 := by
    rw [diag_transport ht hU (from_ad U B)]
    exact H_B ht
  have hn : X ≠ 0 := by
    intro he
    simp [he] at hq
  refine ⟨Submodule.span ℝ {X},(finrank_span_singleton hn).symm,fun Y hy => ?_⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  refine ⟨(MetricHeat.directions 3).smul_mem a hx,fun hy => ?_⟩
  have ha : a ≠ 0 := by intro h; simp [h] at hy
  rw [map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ha) hq

def betaMap : Mat 3 →ₗ[ℝ] ℝ where
  toFun := beta
  map_add' X Y := by simp [beta]; ring
  map_smul' c X := by simp [beta]; ring

theorem beta_nonzero (ht : 0 < t) (hx : Tangent X) (h : H t P0 X X < 0) :
    beta X ≠ 0 := by
  intro he
  rw [H_full ht hx hx,he,zero_mul,mul_zero,add_zero] at h
  exact h.not_ge (mul_nonneg (H_A ht).le (by simp only [← sq]; positivity))

theorem index (ht : 0 < t) (hor : orbit P P0) : IsGreatest (negativeDims t P) 1 := by
  refine ⟨line_negative ht hor,?_⟩
  obtain ⟨U,hU⟩ := hor
  rintro d ⟨S,rfl,h⟩
  let f : S →ₗ[ℝ] ℝ := (betaMap.comp (ad (star U))).domRestrict S
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro X hX
    apply Subtype.ext
    by_contra hn
    obtain ⟨hx,hq⟩ := h X X.property
    have hh := hq hn
    rw [diag_transport ht hU (pull U _)] at hh
    exact beta_nonzero ht (tangent_conj (star U) hx) hh hX
  exact (LinearMap.finrank_le_finrank_of_injective hi).trans_eq (Module.finrank_self ℝ)
end
end HeatKernel.FirstFoot.Triangle
