/-
Construct the distance from the smooth metric tensor on a compact connected Hausdorff manifold, with no initial choice of a metric space.
-/
import PolarHeat.TensorSymmetries
import PolarHeat.IntrinsicPathMetric

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

abbrev intrinsic (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] :
    MetricSpace X := by
  haveI : IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ,E) x) := by
    obtain ⟨G,hG,eq⟩ := H.exists_contMDiff
    exact ⟨G,hG.continuous,eq⟩
  exact pathMetric E X

theorem agrees : letI := intrinsic E X
    IsRiemannianManifold 𝓘(ℝ,E) X := by
  letI := intrinsic E X
  exact ⟨fun _ _ => rfl⟩

theorem symmetric [FiniteDimensional ℝ E] (r : Symmetries E X) :
    letI := intrinsic E X
    Symmetric E X := by
  letI := intrinsic E X
  letI := agrees (E:=E) (X:=X)
  exact iff_symmetric.mp r

end TensorIsometry

end
end PolarHeat.Riemann
