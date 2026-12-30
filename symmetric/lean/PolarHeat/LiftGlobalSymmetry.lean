/-
One pointed lift suffices to make the whole connected compact Riemannian cover symmetric.
-/
import PolarHeat.LiftAtPoint
import PolarHeat.SmoothSymmetries

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  {p : Y → X}

open Set Metric

namespace SmoothCover
variable {E} (e : SmoothCover E p)

include e

variable [FiniteDimensional ℝ E] [CompactSpace Y] [ConnectedSpace Y]
    [IsRiemannianManifold 𝓘(ℝ,E) Y]

theorem global (s : Symmetric E X) (A : Reflections E X)
    {a : Y} {f : Y → Y} (hf : Continuous f) (ha : f a = a)
    (he : ∀ b, p (f b) = A.s (p a) (p b)) : GloballySymmetric E Y := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI : LocallyPathConnectedSpace Y := ChartedSpace.locallyPathConnectedSpace E Y
  haveI : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  intro y
  obtain ⟨g,hg,hi,hh⟩ := move_reflection e.metric.2.1 (fun x => A.s x)
    (Reflection.smooth A).continuous (fun x => (A.point x).1) (fun x => (A.point x).2.1)
    hf ha he y
  have hgi := e.metric.isometry (segments E) g (fun u v => by rw [hh,hh,(A.s _).dist_eq])
  let k : Y ≃ᵢ Y := ⟨g.toEquiv,hgi⟩
  exact ⟨k,e.atPoint (A.point _) k hg hi hh⟩
end SmoothCover
end
end PolarHeat.Riemann
