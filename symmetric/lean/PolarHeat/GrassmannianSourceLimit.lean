/-
The short-time slope in any realization of the oriented Grassmannian of three-planes in eight dimensions with unit turn scale.
-/
import PolarHeat.ExplicitCancellation
import PolarHeat.MetricFromTensor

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

variable [FiniteDimensional ℝ E]
open ThreePlane Levi Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean

theorem grassmannian_slope :
    letI := intrinsic E X
    letI := borel X
    ∀ (P : Ordered 2 → X), Framed (π^2) P →
    ∀ (D : Connection E X) (μ : Measure X) (u : ℝ → X → ℝ),
    IsLevi D → ProbabilityVolume E μ → PointHeat D μ (P (ordered 0)) u →
    let A := fun v : ℝ => P (ordered (ThreePlane.axes 2
      (fun i => π * if i = 0 then 2/3-v else 1/3+v)))
    let c := 405/4 - 27*√3/4*π - 6*π^2
    0 < c ∧
      Tendsto (fun t => deriv (fun v : ℝ => log (u t (A v))) 0 / t) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv (fun v : ℝ => log (u t (A v))) 0 := by
  letI := intrinsic E X
  letI := agrees (E:=E) (X:=X)
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  exact fun _ a _ _ _ h v g => explicit_slope a h v g

end TensorIsometry

end
end PolarHeat.Riemann
