/-
Use a common Euclidean model for the orthogonal tangent planes of a unit sphere.
-/
import PolarHeat.RoundArc
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

/-- One fixed Euclidean model for all the spherical tangent planes. -/
structure Frames (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  basis : ∀ x : UnitVec E, F ≃ₗᵢ[ℝ] (ℝ ∙ x.val)ᗮ

theorem planes (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Nonempty (Frames E (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))) := by
  refine ⟨⟨fun x => ?_⟩⟩
  have hx : (x:E) ≠ 0 := norm_ne_zero_iff.mp (by simp [x.property])
  have h := (ℝ ∙ x.val).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx] at h
  let b := stdOrthonormalBasis ℝ (ℝ ∙ x.val)ᗮ
  let e : Fin (finrank ℝ (ℝ ∙ x.val)ᗮ) ≃ Fin (finrank ℝ E - 1) := finCongr (by omega)
  exact (b.reindex e).repr.symm

namespace Frames
variable (s : Frames E F)

def up (x : UnitVec E) : F →ₗᵢ[ℝ] E :=
  (ℝ ∙ x.val)ᗮ.subtypeₗᵢ.comp (s.basis x).toLinearIsometry

def down (x : UnitVec E) : E →L[ℝ] F :=
  (s.basis x).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto

lemma perp (x : UnitVec E) (v : F) : ⟪x.val,s.up x v⟫ = 0 :=
  mem_orthogonal_singleton_iff_inner_right.mp (s.basis x v).property

lemma up_down (x : UnitVec E) (v : E) :
    s.up x (s.down x v) = v - ⟪x.val,v⟫ • x.val := by
  change (s.basis x ((s.basis x).symm ((ℝ ∙ x.val)ᗮ.orthogonalProjectionOnto v))).val = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (ℝ ∙ x.val)ᗮ.starProjection v = _
  rw [starProjection_orthogonal_val,starProjection_unit_singleton ℝ x.property]

lemma down_up (x : UnitVec E) (v : F) : s.down x (s.up x v) = v := by
  apply (s.up x).injective
  rw [s.up_down,s.perp,zero_smul,sub_zero]

lemma down_center (x : UnitVec E) : s.down x x.val = 0 := by
  apply (s.up x).injective
  rw [s.up_down,real_inner_self_eq_norm_sq,x.property,map_zero,one_pow,one_smul,sub_self]
end Frames
end
end PolarHeat.Round
