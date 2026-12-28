/-
Transformation laws for the correction term in the finite-step equation.
-/
import ClassicalGroups.FullRemainder

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace Rep

variable (a : Rep G V) (b : Rep G E) (c : Rep G W)

theorem hom_comp (g : G) (f : E →L[ℝ] W) (h : V →L[ℝ] E) :
    ((b.hom c).act g f).comp ((a.hom b).act g h) =
      (a.hom c).act g (f.comp h) := by
  apply a.ext_on
  intro x
  rw [ContinuousLinearMap.comp_apply,hom_apply,hom_apply,ContinuousLinearMap.comp_apply]

theorem cross_act [FiniteDimensional ℝ V] (g : G)
    (A : Co V →L[ℝ] V) (B : Co V →L[ℝ] Co V) :
    cross ((a.dual.hom a).act g A) ((a.dual.hom a.dual).act g B) =
      (a.dual.hom a).act g (cross A B) := by
  apply a.dual.ext_on
  intro p
  apply co_ext
  intro q
  obtain ⟨l,rfl⟩ : ∃ l, q = a.dual.act g l := ⟨_,(a.dual.cancel _ _).symm⟩
  rw [cross_eval,hom_apply,hom_apply,dual_apply,dual_apply,cross_eval]

end Rep
end
end HeatKernel.ClassicalGroups.Matching
