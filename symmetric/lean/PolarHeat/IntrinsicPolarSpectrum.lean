/-
The invariant spectrum and the actual classical kernel on an arbitrary symmetric manifold.
-/
import PolarHeat.RestrictedPresentation
import PolarHeat.ProbabilityLayer
import PolarHeat.SpectralFormula
import PolarHeat.ClassicalWalk

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

/-- The invariant spectral lemma for every actual restricted presentation of the manifold. -/
theorem Restricted.spectrum :
    Harmonic.InvariantSpectrum Q Λ (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) := by
  letI := s.compact
  obtain ⟨g,h₀,he,c,a,h⟩ := q.presentation s
  letI := g.discrete
  letI := g.full
  obtain ⟨τ,D,d,hD⟩ := a.bands c.central (s.canonical k)
  haveI := (h k).probability
  obtain ⟨l⟩ := (h k).spectral
  refine d.spectral (D.normalized g.T.pole l.kernel hD) ?_
  intro t ht
  funext x
  have hp := hD t ht _ _ g.T.mem x
  rw [h₀,he] at hp
  exact hp.symm

end
end PolarHeat.Riemann
