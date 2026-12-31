/-
The four main conclusions for a single prescribed pole, using exactly the root set and the geometric degree.
-/
import PolarHeat.GeometricRootProducts
import PolarHeat.ClassicalBadIntervals
import PolarHeat.LeastLengthTorus

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open ProductMetric FlatBlocks
variable (s : Symmetric E X)
include s

theorem Symmetric.all_orders (o : X) :
    ForSource E o (fun u =>
    Affine.Classification E o u (RootList E X) ∧
    (∀ t, 0 < t → ¬Affine.Good E o u t → Affine.BadArc E o u t) ∧
    (CoverCriterion.CompactIrreducible E X → ¬RootList E X → Affine.Fixed E o u) ∧
    (CoverCriterion.CompactIrreducible E X →
      ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
      ∀ L : Submodule ℤ V, (∀ v, v ∈ L ↔ Endpoint E x (A v) x) →
      ∀ k : Dynkin.Shape (restrictedRoots E x A),
        let P := k.Listed L (Nat.card (FundamentalGroup X x))
        Affine.Classification E o u P ∧ (¬P → Affine.Fixed E o u)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L],
      X ≃ᵢ Flat L → Affine.Classification E o u (StandardSum L) ∧
        (¬StandardSum L → Affine.Fixed E o u))) := by
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  letI := s.compact
  letI := s.connected
  letI := borel X
  have ha := Affine.global_order s o
  rw [curvature_products s,root_products s] at ha
  refine ⟨ha.1,?_⟩
  intro μ u v k
  obtain ⟨a,h⟩ := ha.2 μ u v k
  exact ⟨a,(Affine.intervals s o).2 μ u v k,h,fun i => (s.shape_order i o).2 μ u v k,
    fun e => (Affine.torus_order (E:=E) e o).2 μ u v k⟩

end
end PolarHeat.Riemann
