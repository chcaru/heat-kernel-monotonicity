/-
Existence and uniqueness for the point-source equation on an arbitrary compact manifold, without requiring connectedness.
-/
import PolarHeat.PartAtPoint

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ}

theorem sources (v : ProbabilityVolume E μ) :
    ∃ K : ℝ → X → X → ℝ, FundamentalSolution E μ K := by
  have D (x : X) : ∃ f : ℝ → X → ℝ, DeltaSolution E μ x f := by
    obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at v x
    rw [← e]
    exact ⟨_,d.continue_source (k.delta.2 y)⟩
  choose u hu using D
  exact ⟨fun t x => u x t,v,hu⟩

theorem source_unique {o : X} {u w : ℝ → X → ℝ}
    (v : ProbabilityVolume E μ) (a₁ : DeltaSolution E μ o u) (a₂ : DeltaSolution E μ o w)
    {t : ℝ} (ht : 0 < t) (x : X) : u t x = w t x := by
  obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,_,k⟩ := part_at v x
  rw [← e,d.identify a₁ k ht,d.identify a₂ k ht]

end Components
end
end PolarHeat.Riemann
