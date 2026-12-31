/-
Symmetry holds also for pairs on different components.
-/
import PolarHeat.ComponentKernelLaw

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

variable (D : FundamentalSolution E μ K) {t : ℝ}
include D

theorem separate (ht : 0 < t) {x z : X} (hz : z ∉ connectedComponent x) : K t z x = 0 := by
  obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
  rw [← e]
  exact d.outside D k ht (by rwa [u]) y

theorem balance (ht : 0 < t) (x z : X) : K t x z = K t z x := by
  by_cases hz : z ∈ connectedComponent x
  · obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
    rw [← u] at hz
    obtain ⟨w,rfl⟩ := hz
    rw [← e,d.inside D k ht,d.inside D k ht,k.balance t ht y w]
  have hx : x ∉ connectedComponent z :=
    fun h => hz ((connectedComponent_eq h) ▸ mem_connectedComponent)
  rw [separate D ht hx,separate D ht hz]

end Components
end
end PolarHeat.Riemann
