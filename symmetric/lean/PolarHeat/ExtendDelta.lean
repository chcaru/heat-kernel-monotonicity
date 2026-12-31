/-
A solution at a single prescribed pole extends to a classical kernel, even if its values at nonpositive times are arbitrary.
-/
import PolarHeat.DeltaEquivalence

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {K F : ℝ → X → X → ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

theorem DeltaSolution.extend {o : X} (d : DeltaSolution E μ o u) (s : Symmetric E X)
    (v : ProbabilityVolume E μ) :
    ∃ K : ℝ → X → X → ℝ, HeatKernel E μ K ∧ (fun t => K t o) = u := by
  classical
  letI := s.compact
  letI := s.manifold
  letI := s.distance
  letI := s.tensor
  obtain ⟨ν,K,k⟩ := s.kernel.1
  have he := v.unique k.volume
  subst ν
  refine ⟨fun t => Function.update (K t) o (u t),k.replace_kernel ?_,by simp⟩
  intro t ht
  have he : u t = K t o := funext (d.identify k v ht)
  rw [he]
  simp

end
end PolarHeat.Riemann
