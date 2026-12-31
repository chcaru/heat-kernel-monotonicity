/-
Transport the product criterion to the intrinsic sets of roots and periods on each factor.
-/
import PolarHeat.GeometricRootList
import PolarHeat.CurvatureProducts

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem root_tables (s : Symmetric E X) (i : CoverCriterion.CompactIrreducible E X) :
    CurvatureTable E X ↔ RootTable E X := by
  constructor
  · intro h
    obtain ⟨V,a,b,c,ι,d,Q,L,x,A,r,p,hc⟩ := h
    obtain ⟨k⟩ := (s.shape_on_axes i p.flat).1
    refine ⟨V,a,b,c,x,A,L,k,p.flat,p.periods,(s.row_iff i p.flat p.periods k).mpr ?_⟩
    exact ⟨V,a,b,c,ι,d,Q,L,x,A,r,p,hc⟩
  rintro ⟨V,a,b,c,x,A,L,k,h,hl,hk⟩
  exact (s.row_iff i h hl k).mp hk

theorem root_factors (s : Symmetric E X) : CurvatureFactor E X ↔ RootFactor E X := by
  unfold CurvatureFactor RootFactor
  exact or_congr_right (or_congr_right (and_congr_right (root_tables s)))

theorem root_products (s : Symmetric E X) : CurvatureList E X ↔ RootList E X := by
  constructor
  · rintro ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,hu⟩
    have hs := Splits.symmetric_factors e s h
    exact ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,fun i => (root_factors (hs i)).mp (hu i)⟩
  rintro ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,hu⟩
  have hs := Splits.symmetric_factors e s h
  exact ⟨ι,l,Y,m,F,a,b,c,d,j,f,g,z,e,h,fun i => (root_factors (hs i)).mpr (hu i)⟩

end ProductMetric
end
end PolarHeat.Riemann
