/-
A symmetric quotient with multiplicative fibers is a Lie group with bi-invariant metric.
-/
import PolarHeat.LieOperationsDescent

open Bundle Manifold Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [ChartedSpace E X] [ChartedSpace T Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    (s : Symmetric E X) (u : Symmetric T Y)

local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,T)
include s u

theorem LocalCover.quotient_group [Group X] [LieGroup I ∞ X] {p : X → Y}
    (c : LocalCover p) (h : Compatible p)
    (l : ∀ x : X, Isometry (fun z => x * z)) (r : ∀ x : X, Isometry (fun z => z * x)) :
    ∃ (_ : Group Y) (F : X →* Y), (F : X → Y) = p ∧ LieGroup J ∞ Y ∧
      (∀ y : Y, Isometry (fun z => y * z)) ∧ ∀ y : Y, Isometry (fun z => z * y) := by
  haveI := s.compact
  haveI := u.compact
  obtain ⟨gr,F,hF⟩ := h.descend c.1
  have k : LocalCover F := by rwa [hF]
  obtain ⟨A⟩ := s.reflections
  obtain ⟨B⟩ := u.reflections
  exact ⟨_,F,hF,k.quotient_lie s u,descends_translations (k.covering B.joined A.joined) l r⟩

end
end PolarHeat.Riemann
