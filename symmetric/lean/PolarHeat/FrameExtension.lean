/-
Extend any finite assignment of vectors with equal Gram matrices by successive orthogonal reflections.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped RealInnerProductSpace
open Module

theorem frame_extension {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : ι → E) (h : ∀ i j, ⟪u i,u j⟫ = ⟪v i,v j⟫) (s : Finset ι) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, R (u i) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl _ _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨R,hR⟩ := ih
    have hn : ‖R (u i)‖ = ‖v i‖ := by
      have he := h i i
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
      rw [R.norm_map]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
    let K := (ℝ ∙ (R (u i) - v i))ᗮ
    refine ⟨R.trans K.reflection,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · exact Submodule.reflection_sub hn
    refine (K.reflection_mem_subspace_eq_self ?_).trans (hR j e)
    change R (u j) ∈ (ℝ ∙ (R (u i) - v i))ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_left,
      R.inner_map_map,h,hR _ e,sub_self]

end
end PolarHeat.Grassmann
