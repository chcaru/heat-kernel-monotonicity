/-
Both cut tests on arbitrary compact Riemannian manifolds. A smooth curve is only required to be differentiable at the point of evaluation.
-/
import PolarHeat.ComponentCutScale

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

theorem cuts :
    (∀ (a : X) (c : ℝ → X) (B : ℝ),
      MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 →
      riemannianEDist 𝓘(ℝ,E) a (c 0) < ⊤ →
      HasDerivAt (fun u => (riemannianEDist 𝓘(ℝ,E) a (c u)).toReal^2/2) B 0 →
      Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t a (c u))) 0)
        (𝓝[>] 0) (𝓝 (-B))) ∧
    (∀ a b : X, (Part.paths E a b).Infinite →
      Tendsto (fun t : ℝ => t^((Module.finrank ℝ E:ℝ)/2) *
        Real.exp ((riemannianEDist 𝓘(ℝ,E) a b).toReal^2/(4*t)) * K t a b)
        (𝓝[>] 0) atTop) := by
  constructor
  · intro x c B hc hr hb
    obtain ⟨Y,m,c',a,g,h,r,b,n,M,B',p,y,L,d,e,u,k⟩ := part_at D.1 x
    subst x
    exact d.log_limit D k y hc hr hb
  intro x z hm
  obtain ⟨Y,m,c',a,g,h,r,b,n,M,B',p,y,L,d,e,u,k⟩ := part_at D.1 x
  subst x
  have hz : riemannianEDist 𝓘(ℝ,E) (p y) z < ⊤ := by
    obtain ⟨f,h₀,h₁,hf⟩ := hm.nonempty
    rw [← h₀,← h₁,hf]
    exact ENNReal.ofReal_lt_top
  obtain ⟨w,rfl⟩ := d.remains (Set.mem_range_self y) hz
  exact d.cut_limit D k y w hm

end Components
end
end PolarHeat.Riemann
