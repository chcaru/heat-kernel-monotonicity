/-
The sharp logarithmic formula is uniform over every finite-distance pair on an arbitrary compact manifold.
-/
import PolarHeat.ScaledLogAsymptotic
import PolarHeat.AllCompactFrames
import PolarHeat.ComponentPaths

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

open Levi

theorem uniform_log (δ : ℝ) (hδ : 0 < δ) :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    ∀ {C : Connection E X} {μ : Measure X} {K : ℝ → X → X → ℝ},
    IsLevi C → ProbabilityVolume E μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : X, riemannianEDist 𝓘(ℝ,E) x y < ⊤ →
      |4*t * Real.log (K t x y) + (riemannianEDist 𝓘(ℝ,E) x y).toReal^2| < δ := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  intro C μ K h v u
  have D : FundamentalSolution E μ K := ⟨v,fun o => h.point_heat.mp (u o)⟩
  apply common_time
  intro a
  obtain ⟨Y,m,c,g,b,q,r,l,z,M,B,p,y,L,d,e,_,k⟩ := part_at v a
  letI : Nonempty Y := ⟨y⟩
  refine ⟨Set.range p,d.embedding.isOpen_range,⟨y,e⟩,?_⟩
  filter_upwards [k.scaled_log (inv_pos.mpr (d.mass_pos v)) hδ,self_mem_nhdsWithin]
    with t ht hp x hx w hw
  obtain ⟨j,rfl⟩ := d.remains hx hw
  obtain ⟨i,rfl⟩ := hx
  rw [d.inside D k hp,d.finite]
  exact ht i j

end Components
end
end PolarHeat.Riemann
