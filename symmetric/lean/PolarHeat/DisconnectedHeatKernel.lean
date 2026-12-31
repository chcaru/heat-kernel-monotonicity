/-
The continuous-data kernel and the point-source kernel agree on arbitrary compact manifolds, including pairs on different components.
-/
import PolarHeat.LocalSolutionPatch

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

theorem classical : HeatKernel E μ K where
  volume := D.1
  continuous t ht := (regular D t ht).continuous
  solves f hf := by
    constructor
    · rintro ⟨t,x⟩ ⟨ht,_⟩
      obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
      subst x
      exact d.continuous_here (u:=action μ K f) (d.solve D k hf).continuous ht y
    · intro t ht x
      obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
      subst x
      exact (d.twice_at _ _).mp ((d.solve D k hf).twice _ ht _)
    intro t ht x
    obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
    subst x
    rw [← d.laplace]
    exact (d.solve D k hf).equation _ ht _

omit D in
theorem equivalence : FundamentalSolution E μ K ↔ HeatKernel E μ K := by
  refine ⟨classical,fun k => ?_⟩
  obtain ⟨L,d⟩ := sources k.volume
  have he := (k.identify (classical d)).2
  refine ⟨k.volume,fun x => ?_⟩
  have a := d.2 x
  refine ⟨a.continuous.congr (fun b hb => congrFun (congrFun (he _ hb.1) x) b.2),
    fun t ht => ?_,fun t ht y => ?_,fun f hf => ?_⟩
  · simp only [he _ ht]
    exact a.twice t ht
  · simp only [he _ ht]
    exact (a.equation t ht y).congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds ht] with s hs using congrFun (congrFun (he s hs) x) y)
  apply (a.initial _ hf).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [he _ ht]

end Components
end
end PolarHeat.Riemann
