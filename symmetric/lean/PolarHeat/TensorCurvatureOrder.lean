/-
All manifold claims from a smooth tensor and its symmetries. The classification list uses curvature eigenspaces, geodesic returns and actual smooth products.
-/
import PolarHeat.CurvatureProducts
import PolarHeat.CurvatureOrder
import PolarHeat.TensorManifoldOrder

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

variable [FiniteDimensional ℝ E] (r : Symmetries E X)
include r

open ProductMetric PDE

theorem curvature_order (o : X) :
    letI := intrinsic E X
    (∀ x y : X, edist x y = riemannianEDist 𝓘(ℝ,E) x y) ∧
    ForSource E o (fun u => Affine.Classification E o u (CurvatureList E X) ∧
      (CoverCriterion.CompactIrreducible E X → ¬CurvatureList E X → Affine.Fixed E o u)) ∧
    (CoverCriterion.CompactIrreducible E X →
      (∀ (x : X) (z : TangentSpace 𝓘(ℝ,E) x),
        ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), z ∈ F ∧ FlatAxes E x F.subtypeₗᵢ) ∧
      (∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
          (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
        ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Factor V) (L : Submodule ℤ V),
          CurvatureData E x A Q L ∧ Nonempty (Cartan Q)) ∧
      ForSource E o (fun u =>
        ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
          (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
          {ι : Type} [Fintype ι] {Q : ι → Factor V} {L : Submodule ℤ V},
          CurvatureData E x A Q L → Nonempty (Cartan Q) ∧
            ∀ c : Cartan Q, Affine.Classification E o u (c.Listed L) ∧
              (¬c.Listed L → Affine.Fixed E o u))) := by
  letI := intrinsic E X
  have s := symmetric r
  rw [← curvature_products s]
  exact ⟨s.intrinsic,Affine.global_order s o,fun i => s.curvature_order i o⟩

end TensorIsometry
end
end PolarHeat.Riemann
