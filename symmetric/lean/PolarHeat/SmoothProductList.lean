/-
Two equivalent descriptions of the list, including the empty product.
-/
import PolarHeat.RealizeListedProduct

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem list (s : Symmetric E X) : Listed X ↔ SmoothListed E X := by
  refine ⟨smooth s,?_⟩
  rintro ⟨ι,l,Y,m,F,a,b,c,d,f,e,h,hu⟩
  have h' := (criterion e s (fun i => (hu i).1)).mp h
  refine ⟨ι,l,Y,m,⟨e,h'⟩,fun i => ?_⟩
  rcases (hu i).2 with h₁|h₂|⟨h₃,h₄⟩
  · exact .inl h₁.listed
  · exact .inr (.inl h₂)
  · exact .inr (.inr ⟨h₃,F i,a i,b i,c i,d i,f i,(hu i).1,h₄⟩)

end ProductMetric

end
end PolarHeat.Riemann
