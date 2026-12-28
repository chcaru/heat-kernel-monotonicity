/-
An invariant scalar with zero first jet on the critical locus is a smooth quadratic form in the differential.
-/
import ClassicalGroups.LinearDivision

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace G]

theorem quadratic_factor {q : E → Co V} (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (hu : ∀ g x, x ∈ S.K → q (S.a.act g x) = S.b.dual.act g (q x))
    (hi : S.Inv f) (hn : S.Clean q)
    (hz : ∀ x ∈ S.K, q x = 0 → f x = 0 ∧ S.diff f x = 0) :
    ∃ M : E → Co V →L[ℝ] V, ContDiff ℝ ∞ M ∧ (∀ x ∈ S.K, q x (M x (q x)) = f x) ∧
      ∀ g x, M (S.a.act g x) = (S.b.dual.hom S.b).act g (M x) := by
  obtain ⟨L,hL,he⟩ := S.divide hq hf (fun x hx h => (hz x hx h).1) hn
  obtain ⟨A,hA,hv⟩ := S.divide hq hL (fun x hx h => (he x hx).2 h (hz x hx h).2) hn
  let B := fun x => (reflex (V := V)).symm.toContinuousLinearMap.comp (A x)
  have ht : ContDiff ℝ ∞ B := contDiff_const.clm_comp hA
  let T := fun x => (q x).comp (ContinuousLinearMap.apply ℝ V (q x))
  refine average_selection S.a (S.b.dual.hom S.b) ht T f ?_
  intro g x hx
  let y := S.a.act g⁻¹ x
  have hy := S.mem g⁻¹ hx
  change q x (((S.b.dual.hom S.b).act g (B y)) (q x)) = f x
  have h : q y (B y (q y)) = f y := by
    change q y (reflex.symm (A y (q y))) = _
    rw [reflex_back,(hv y hy).1,(he y hy).1]
  have hq' : q x = S.b.dual.act g (q y) := by rw [← hu _ _ hy]; simp
  rw [hq',Rep.hom_apply,Rep.dual_apply,h,hi g⁻¹ _ hx]

end Scene
end
end HeatKernel.ClassicalGroups.Matching
