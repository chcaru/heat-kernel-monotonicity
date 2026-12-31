/-
The geometric list is unchanged when arbitrary smooth factors are allowed and the table uses compact smooth covers.
-/
import PolarHeat.ClassicalProductList

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem piece (s : Symmetric E X) : SmoothPiece E X ↔ FactorList E X := by
  unfold SmoothPiece FactorList
  rw [FlatBlocks.single_iff,CoverCriterion.irreducible s]

theorem products (s : Symmetric E X) : SmoothListed E X ↔ ProductList E X := by
  constructor
  · rintro ⟨ι,l,Y,m,F,a,b,c,d,f,e,h,hu⟩
    exact ⟨ι,l,Y,m,F,a,b,c,d,fun i => (hu i).1.manifold,f,fun i => (hu i).1.distance,
      fun i => (hu i).1.tensor,e,h,fun i => (piece (hu i).1).mp (hu i).2⟩
  rintro ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,hu⟩
  have hs := Splits.symmetric_factors e s h
  exact ⟨ι,l,Y,m,F,a,b,c,d,f,e,h,fun i => ⟨hs i,(piece (hs i)).mpr (hu i)⟩⟩

end ProductMetric

end
end PolarHeat.Riemann
