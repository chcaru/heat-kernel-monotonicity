/-
Every point belongs to a compact connected open component with its intrinsic tensor, distance, probability volume and classical heat kernel.
-/
import PolarHeat.ContinuedSource

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ}

theorem part_at (v : ProbabilityVolume E μ) (x : X) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace E Y) (_ : IsManifold 𝓘(ℝ,E) ∞ Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
      (_ : IsRiemannianManifold 𝓘(ℝ,E) Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (_ : MeasurableSpace Y) (_ : BorelSpace Y)
      (p : Y → X) (a : Y) (L : ℝ → Y → Y → ℝ),
      Part E p ∧ p a = x ∧ Set.range p = connectedComponent x ∧ HeatKernel E (portion μ p) L := by
  letI := ChartedSpace.locallyPathConnectedSpace E X
  let Y := connectedComponent x
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace Y := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let p : Y → X := Subtype.val
  have hp : Topology.IsOpenEmbedding p := isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  let h := hp.isLocalHomeomorph
  letI := Pullback.charts E h
  letI := Pullback.manifold E h
  letI := Pullback.tensor E h
  letI := Pullback.smooth_tensor E h
  letI := Pullback.distance E h
  letI := Pullback.intrinsic E h
  letI := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  have a : Part E p := open_part h hp
  have b := a.volume v
  letI := b.1
  obtain ⟨L,k⟩ := Diffusion.PointFlow.exists_classical b
  exact ⟨Y,Pullback.distance E h,Pullback.charts E h,Pullback.manifold E h,
    Pullback.tensor E h,Pullback.smooth_tensor E h,Pullback.intrinsic E h,
    inferInstance,inferInstance,borel Y,⟨rfl⟩,p,⟨x,mem_connectedComponent⟩,L,a,rfl,Subtype.range_val,k⟩

end Components
end
end PolarHeat.Riemann
