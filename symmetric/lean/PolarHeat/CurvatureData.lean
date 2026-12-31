/-
Curvature-only definition of the restricted roots with periods given by return of the initial value geodesics.
-/
import PolarHeat.ManifoldCurvature
import PolarHeat.ExponentialEndpoint
import PolarHeat.ManifoldList

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open Real PDE Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι]

/-- A maximal flat tangent subspace, tested by the Jacobi operators. -/
def FlatAxes (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) : Prop :=
  ∀ z, z ∈ A.range ↔ ∀ v, curvatureAt E x z (A v) (A v) = 0

/-- All joint eigenvectors, including zero. The turns convention contributes π twice. -/
def JointVectors (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) (a : V) :=
  {z | ∀ u v, curvatureAt E x z (A v) (A u) = (π*⟪a,u⟫ * (π*⟪a,v⟫)) • z}

/-- The roots with one sign chosen from each pair. Their multiplicities are the
dimensions of the simultaneous curvature eigenspaces. -/
structure CurvatureData (x : X) (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (Q : ι → Factor V) (L : Submodule ℤ V) : Prop where
  flat : FlatAxes E x A
  periods : ∀ v, v ∈ L ↔ Endpoint E x (A v) x
  simple : PDE.Simple Q
  nonzero : ∀ i, (Q i).a ≠ 0
  roots : ∀ a : V, a ≠ 0 →
    ((∃ z ∈ JointVectors E x A a, z ≠ 0) ↔ ∃ i, a = (Q i).a ∨ a = -(Q i).a)
  rank : ∀ i, (Q i).m =
    (finrank ℝ (Submodule.span ℝ (JointVectors E x A (Q i).a)) : ℝ)

end
end PolarHeat.Riemann
