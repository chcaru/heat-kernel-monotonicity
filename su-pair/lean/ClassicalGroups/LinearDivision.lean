/-
An equivariant covector field vanishing at the critical points factors through the differential.
-/
import ClassicalGroups.LieScene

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

theorem linear_factor {q p : E → Co V} (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p)
    (hu : ∀ g x, x ∈ S.K → q (S.a.act g x) = S.b.dual.act g (q x))
    (hv : ∀ g x, x ∈ S.K → p (S.a.act g x) = S.b.dual.act g (p x))
    (hn : S.Clean q) (hz : ∀ x ∈ S.K, q x = 0 → p x = 0) :
    ∃ B : E → Co V →L[ℝ] Co V, ContDiff ℝ ∞ B ∧ (∀ x ∈ S.K, B x (q x) = p x) ∧
      ∀ g x, B (S.a.act g x) = (S.b.dual.hom S.b.dual).act g (B x) := by
  obtain ⟨L,hL,he⟩ := S.divide hq hp hz hn
  refine average_selection S.a (S.b.dual.hom S.b.dual) hL
    (fun x => ContinuousLinearMap.apply ℝ (Co V) (q x)) p ?_
  intro g x hx
  change ((S.b.dual.hom S.b.dual).act g (L (S.a.act g⁻¹ x))) (q x) = p x
  rw [Rep.hom_eval,← hu _ _ hx,(he _ (S.mem _ hx)).1,hv _ _ hx,Rep.cancel]

end Scene
end
end HeatKernel.ClassicalGroups.Matching
