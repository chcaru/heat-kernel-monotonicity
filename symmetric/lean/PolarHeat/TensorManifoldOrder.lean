/-
Theorems 1.1, 1.2 and 12.1 starting with the smooth metric tensor and the point symmetries alone.
-/
import PolarHeat.MetricFromTensor
import PolarHeat.LeastLengthTable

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

open ProductMetric

theorem manifold_order (o : X) :
    letI := intrinsic E X
    (∀ x y : X, edist x y = riemannianEDist 𝓘(ℝ,E) x y) ∧
    ForSource E o (fun u => Affine.Classification E o u (ProductList E X) ∧
      (CoverCriterion.CompactIrreducible E X → ¬ProductList E X → Affine.Fixed E o u)) ∧
    (CoverCriterion.CompactIrreducible E X → HasCoordinates E X ∧
      ForSource E o (fun u =>
        ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
          {ι : Type} [Fintype ι] {Q : ι → PDE.Factor V} {L : Submodule ℤ V},
          Restricted E X Q L → ∀ c : Cartan Q, Affine.Classification E o u (c.Listed L) ∧
            (¬c.Listed L → Affine.Fixed E o u))) := by
  letI := intrinsic E X
  have s := symmetric r
  exact ⟨s.intrinsic,Affine.global_order s o,fun i => Affine.table_order s i o⟩

end TensorIsometry

end
end PolarHeat.Riemann
