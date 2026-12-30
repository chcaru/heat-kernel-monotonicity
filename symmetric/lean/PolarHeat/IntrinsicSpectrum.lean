/-
Uniform density of Laplacian eigenfunctions on a compact symmetric manifold.
-/
import PolarHeat.DenseSpectrum
import PolarHeat.VolumeIsometry

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

theorem Symmetric.law (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    Modes.Law μ := by
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := s.compact
  haveI := s.connected
  exact ⟨fun e => ⟨e.continuous.measurable,(v.map E e).unique v⟩,s.metrics.2,s.metrics.1⟩

theorem Symmetric.openPos (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    μ.IsOpenPosMeasure := by
  haveI := s.compact
  haveI := v.1
  obtain ⟨S⟩ := s.metrics.2
  exact (s.law v).invariant.support S s.metrics.1

/-- Approximation by finite linear combinations of classical eigenfunctions.
The conclusion concerns all continuous data, in the uniform norm. -/
theorem Symmetric.spectral [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    Dense ((⨆ r, Modes.space E X r : Submodule ℝ C(X,ℝ)) : Set C(X,ℝ)) := by
  haveI := s.distance
  haveI := s.tensor
  haveI := s.connected
  haveI := v.1
  haveI := s.openPos v
  exact (s.law v).dense E
end
end PolarHeat.Riemann
