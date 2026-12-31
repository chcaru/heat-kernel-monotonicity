/-
Construct the model used in the point-source cancellation statement with the intrinsic distance and normalized frame parameters.
-/
import PolarHeat.MetricIdentification

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open ThreePlane ThreePlane.Flat ClassicalType Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean
theorem unit_turn_model :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (_ : ConnectedSpace X)
      (_ : ChartedSpace E X) (_ : IsManifold 𝓘(ℝ,E) ∞ X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ,E) x)) (P : Ordered 2 → X),
      letI := TensorIsometry.intrinsic E X
      Framed (π^2) P := by
  obtain ⟨X,m,c,g,P,s,_,_,a,_⟩ := ThreePlane.Flat.any_scale (s:=2) (by decide)
    (show 0 < π^2 by positivity)
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  letI := s.connected
  refine ⟨odd 2,inferInstance,inferInstance,inferInstance,X,m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace,
    inferInstance,s.compact,s.connected,c,s.manifold,g,s.tensor,P,?_⟩
  rw [TensorIsometry.reconstruct]
  exact a

end
end PolarHeat.Riemann
