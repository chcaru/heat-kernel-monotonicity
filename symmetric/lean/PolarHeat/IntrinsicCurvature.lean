/-
The actual Riemann curvature at every point of the smooth symmetric manifold equals the signed representative triple bracket.
-/
import PolarHeat.ExponentialMetricJet
import PolarHeat.ManifoldCurvature

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

open Geometry NormalCurvature

attribute [local instance] tangentFinite

theorem curvature (u w : TangentSpace 𝓘(ℝ,E) x) :
    curvatureAt E x v u w = -(R.pair h x).rho v u w := by
  let A := R.Exp h x
  have hp : Positive (induced E A 0) := NormalCurvature.positive (R.radial_second h x)
  have hr := Parameters.regular_of_positive (R.Exp_smooth h x) rfl hp
  have he := hr.curvature (R.Exp_smooth h x) v u w
  rw [R.initial h x,R.initial h x,R.initial h x,R.initial h x,
    R.Exp_zero h,NormalCurvature.triple (R.radial_second h x)] at he
  exact he.symm

theorem jacobi_curvature (u w : TangentSpace 𝓘(ℝ,E) x) :
    curvatureAt E x w v u = (R.pair h x).jac u v w := by
  rw [R.curvature h,(R.pair h x).rho_flip w v,neg_neg]
  rfl

end Reflections
end
end PolarHeat.Riemann
