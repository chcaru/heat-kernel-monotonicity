/-
The unit sphere with its standard surface measure and the orthogonal action.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

abbrev S (V : Type) [NormedAddCommGroup V] := sphere (0:V) 1

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma unit (x : S V) : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property

def act (T : V ≃ₗᵢ[ℝ] V) : S V ≃ₜ S V where
  toFun x := ⟨T x.val,mem_sphere_zero_iff_norm.mpr (by rw [T.norm_map,unit])⟩
  invFun x := ⟨T.symm x.val,mem_sphere_zero_iff_norm.mpr (by rw [T.symm.norm_map,unit])⟩
  left_inv x := Subtype.ext (T.symm_apply_apply _)
  right_inv x := Subtype.ext (T.apply_symm_apply _)
  continuous_toFun := (T.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtype_val).subtype_mk _

open scoped Pointwise

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma cone (T : V ≃ₗᵢ[ℝ] V) (A : Set (S V)) :
    Set.Ioo (0:ℝ) 1 • (Subtype.val '' (act T ⁻¹' A)) =
      T ⁻¹' (Set.Ioo (0:ℝ) 1 • (Subtype.val '' A)) := by
  ext y
  constructor
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨r,hr,T x.val,⟨act T x,hx,rfl⟩,(map_smul T r x.val).symm⟩
  rintro ⟨r,hr,_,⟨x,hx,rfl⟩,he⟩
  refine ⟨r,hr,T.symm x.val,⟨(act T).symm x,?_,rfl⟩,?_⟩
  · simpa using hx
  apply T.injective
  rw [map_smul,T.apply_symm_apply]
  exact he

end
end PolarHeat.Round.Harmonics
