/-
The conventional point-source and continuous-data definitions are equivalent on the entire manifold domain.
-/
import PolarHeat.DeltaExistence
import PolarHeat.ClassicalWalk

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {K F : ℝ → X → X → ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

theorem Symmetric.delta_iff (s : Symmetric E X) :
    FundamentalSolution E μ K ↔ HeatKernel E μ K := by
  letI := s.compact
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  refine ⟨?_,HeatKernel.delta⟩
  rintro ⟨v,u⟩
  obtain ⟨ν,L,k⟩ := s.kernel.1
  have he := v.unique k.volume
  subst ν
  exact k.replace_kernel (fun _ ht => funext fun o => funext fun x =>
    ((u o).identify k v ht x).symm)

theorem Symmetric.source_at (s : Symmetric E X) (o : X) (v : ProbabilityVolume E μ) :
    (∃ f, DeltaSolution E μ o f) ∧
      ∀ f g, DeltaSolution E μ o f → DeltaSolution E μ o g →
        ∀ t, 0 < t → f t = g t := by
  letI := s.compact
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  obtain ⟨ν,L,k⟩ := s.kernel.1
  have he := v.unique k.volume
  subst ν
  exact ⟨⟨_,k.delta.2 o⟩,fun _ _ a b _ ht => funext fun x =>
    (a.identify k v ht x).trans (b.identify k v ht x).symm⟩

end
end PolarHeat.Riemann
