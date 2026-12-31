/-
Existence, uniqueness and support for the Levi-Civita point-source equation on every nonempty compact manifold. A compatible metric is used only for its topology.
-/
import PolarHeat.CompactCutTests
import Mathlib.Geometry.Manifold.Metrizable

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Nonempty X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

open Levi

theorem kernel :
    letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
    letI := TopologicalSpace.metrizableSpaceMetric X
    letI := borel X
    (∃ C : Connection E X, IsLevi C) ∧
    ∃ (μ : Measure X) (K : ℝ → X → X → ℝ), HeatKernel E μ K ∧
      (∀ C : Connection E X, IsLevi C → ∀ o, PointHeat C μ o (fun t => K t o)) ∧
      (∀ (C : Connection E X) (ν : Measure X) (o : X) (u : ℝ → X → ℝ),
        IsLevi C → ProbabilityVolume E ν → PointHeat C ν o u →
          ν = μ ∧ ∀ t, 0 < t → u t = K t o) ∧
      (∀ t, 0 < t → ∀ x y, (y ∈ connectedComponent x → 0 < K t x y) ∧
        (y ∉ connectedComponent x → K t x y = 0)) := by
  letI := Manifold.metrizableSpace 𝓘(ℝ,E) X
  letI := TopologicalSpace.metrizableSpaceMetric X
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,v⟩ := volume_exists E X
  obtain ⟨K,D⟩ := sources v
  refine ⟨⟨cov E X,exists_levi⟩,μ,K,classical D,fun C h o => h.point_heat.mpr (D.2 o),?_,?_⟩
  · intro C ν o u hc hν hu
    have he := hν.unique v
    subst ν
    exact ⟨rfl,fun _ ht => funext fun x => source_unique v (hc.point_heat.mp hu) (D.2 o) ht x⟩
  intro t ht x z
  constructor
  · intro hz
    obtain ⟨Y,m,c,a,g,h,r,b,n,M,B,p,y,L,d,e,u,k⟩ := part_at D.1 x
    rw [← u] at hz
    obtain ⟨w,rfl⟩ := hz
    rw [← e,d.inside D k ht]
    exact mul_pos (inv_pos.mpr (d.mass_pos v)) (k.positive ht _ _)
  intro hz
  rw [balance D ht]
  exact separate D ht hz

end Components
end
end PolarHeat.Riemann
