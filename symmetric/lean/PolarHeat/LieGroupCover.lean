/-
The universal Riemannian cover of a compact bi-invariant group carries the lifted Lie group structure and metric.
-/
import PolarHeat.LiftedBiInvariant

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [Group X]
    {p : Y → X}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [ChartedSpace E Y] [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]

local notation "I" => 𝓘(ℝ,E)

theorem SmoothCover.group [CompactSpace Y] [SimplyConnectedSpace Y]
    [LieGroup I ∞ X] [IsManifold I ∞ Y] (c : SmoothCover E p) (hy : PolarHeat.Joined Y)
    (l : ∀ x : X, Isometry (fun z => x * z)) (r : ∀ x : X, Isometry (fun z => z * x)) :
    ∃ (_ : Group Y) (F : Y →* X), (F : Y → X) = p ∧ LieGroup I ∞ Y ∧
      (∀ y : Y, Isometry (fun z => y * z)) ∧ ∀ y : Y, Isometry (fun z => z * y) := by
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  letI : ChartedSpace (E × E) (Y × Y) := prodChartedSpace E Y E Y
  haveI : LocallyPathConnectedSpace (Y × Y) :=
    ChartedSpace.locallyPathConnectedSpace (E × E) (Y × Y)
  haveI : IsTopologicalGroup X := topologicalGroup_of_lieGroup I ∞
  obtain ⟨u,hu⟩ := c.metric.1 1
  obtain ⟨b⟩ := c.metric.ops hu
  letI := b.group c.metric hu
  obtain ⟨inst,F,hF⟩ := b.topology c.metric hu
  have t : SmoothCover E F := by rwa [hF]
  exact ⟨_,F,hF,t.lift_group,t.metric.bi hy l r⟩

end
end PolarHeat.Riemann
