/-
The log derivative on the oriented three-plane quotient of orthonormal frames for the trace-Hessian heat equation and ordinary unit point mass.
-/
import PolarHeat.FramedSymmetric
import PolarHeat.GrassmannPaperLimit
import PolarHeat.IntrinsicRadialSource
import PolarHeat.ClassicalWalk

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]

open ThreePlane IsolatedSymmetry Levi Real
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {u : ℝ → X → ℝ} {D : Connection E X}

open ThreePlane.Flat ClassicalType

theorem framed_slope {P : Ordered 2 → X} (a : Framed (π^2) P)
    (hc : IsLevi D) (v : ProbabilityVolume E μ)
    (g : PointHeat D μ (P (angles 0)) u) :
    let x := ClassicalType.point (ThreePlane.Flat.axis 2) 1 2
    let d := direction (ThreePlane.Flat.axis 2) 1 2
    let C := 405/4 - 27*√3/4*π - 6*π^2
    0 < C ∧ Tendsto (fun t => deriv (fun v : ℝ =>
      log (u t (P (angles (x+v • d))))) 0 / t)
        (𝓝[>] (0:ℝ)) (𝓝 C) := by
  have s := framed_symmetric (E:=E) (by decide : 0 < 2) a
  obtain ⟨K,k,rfl⟩ := (hc.point_heat.mp g).extend s v
  exact normalized_slope a (s.canonical k)

end
end PolarHeat.Riemann
