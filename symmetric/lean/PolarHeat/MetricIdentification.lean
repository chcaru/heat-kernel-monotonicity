/-
For any compatible Riemannian metric space the length distance reconstructed from the tensor agrees with the supplied metric space.
-/
import PolarHeat.GrassmannianSourceLimit

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [m : MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]

open ThreePlane IsolatedSymmetry Levi Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean

omit [FiniteDimensional ℝ E] in
theorem TensorIsometry.reconstruct : TensorIsometry.intrinsic E X = m := by
  apply MetricSpace.ext
  have he : (TensorIsometry.intrinsic E X).toDist.dist = m.toDist.dist := by
    funext x y
    calc
      _ = (riemannianEDist 𝓘(ℝ,E) x y).toReal := by
        letI := TensorIsometry.intrinsic E X
        letI := TensorIsometry.agrees (E:=E) (X:=X)
        rw [dist_edist,IsRiemannianManifold.out («I» := 𝓘(ℝ,E))]
      _ = _ := by rw [← IsRiemannianManifold.out,← dist_edist]
  exact congrArg Dist.mk he

end
end PolarHeat.Riemann
