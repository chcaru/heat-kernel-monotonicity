/-
Choose a great circle through any two given points, including coincident or antipodal endpoints.
-/
import PolarHeat.SphereCircle

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

theorem direction [Nonempty (UnitVec F)] (v : F) : ∃ u : UnitVec F, ‖v‖ • u.val = v := by
  by_cases h : v = 0
  · exact ⟨Classical.arbitrary _,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  exact ⟨⟨‖v‖⁻¹ • v,by simp [norm_smul,hn]⟩,smul_inv_smul₀ hn v⟩

namespace Frames
variable (s : Frames E F)

lemma sin_length (x y : UnitVec E) : ‖s.down x y.val‖ = sin (angle x y) := by
  have hh : 0 ≤ sin (angle x y) := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  apply (sq_eq_sq₀ (norm_nonneg _) hh).mp
  rw [← (s.up x).norm_map,s.up_down,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,x.property,y.property,mul_one,sq_abs]
  have he := sin_sq_add_cos_sq (angle x y)
  rw [cosine] at he
  rw [real_inner_comm x.val y.val]
  linarith

lemma circle_to [Nonempty (UnitVec F)] (x y : UnitVec E) :
    ∃ u : UnitVec F, s.circle x u (angle x y) = y := by
  obtain ⟨u,hu⟩ := direction (s.down x y.val)
  rw [s.sin_length] at hu
  refine ⟨u,Subtype.ext ?_⟩
  simp only [circle,cosine]
  rw [← map_smul,hu,s.up_down,add_sub_cancel]
end Frames
end
end PolarHeat.Round
