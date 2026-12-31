/-
The global classification list is unchanged when read entirely from curvature and geodesic returns.
-/
import PolarHeat.CurvatureProductList

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem curvature_tables (s : Symmetric E X) : InTable E X ↔ CurvatureTable E X := by
  constructor
  · rintro ⟨V,a,b,c,ι,d,Q,L,q,r,h⟩
    obtain ⟨x,A,p⟩ := s.curvature_iff.mp ⟨q⟩
    exact ⟨V,a,b,c,ι,d,Q,L,x,A,r,p,h⟩
  rintro ⟨V,a,b,c,ι,d,Q,L,x,A,r,p,h⟩
  obtain ⟨q⟩ := s.curvature_iff.mpr ⟨x,A,p⟩
  exact ⟨V,a,b,c,ι,d,Q,L,q,r,h⟩

theorem curvature_factors (s : Symmetric E X) : FactorList E X ↔ CurvatureFactor E X := by
  unfold FactorList CurvatureFactor
  rw [curvature_tables s]

theorem curvature_products (s : Symmetric E X) : ProductList E X ↔ CurvatureList E X := by
  constructor
  · rintro ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,hu⟩
    have hs := Splits.symmetric_factors e s h
    exact ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,fun i => (curvature_factors (hs i)).mp (hu i)⟩
  rintro ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,hu⟩
  have hs := Splits.symmetric_factors e s h
  exact ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,fun i => (curvature_factors (hs i)).mpr (hu i)⟩

end ProductMetric
end
end PolarHeat.Riemann
