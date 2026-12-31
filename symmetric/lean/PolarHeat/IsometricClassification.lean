/-
Theorems 1.1 and 12.1 from the Riemannian manifold and isolated symmetries, with smooth products and covers.
-/
import PolarHeat.IsolatedSymmetricSpaces
import PolarHeat.SmoothIrreducibleCriterion
import PolarHeat.TensorClassification

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X] (r : Reflects X)
include r

theorem classification :
    ForHeat E X (fun K => Equivalent K (SmoothListed E X) ∧
      (¬SmoothListed E X → {t | Good K t}.Finite) ∧
      ∀ o : X, PoleClaim K o (SmoothListed E X) ∧
        (CoverCriterion.CompactIrreducible E X → ¬SmoothListed E X → LateRiseAt K o)) := by
  have s : Symmetric E X := criterion.mpr r
  rw [← propext (CoverCriterion.irreducible s)]
  exact ProductMetric.classification s

end IsolatedSymmetry

end
end PolarHeat.Riemann
