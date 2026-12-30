/-
Discharge the entire spectral and measure-theoretic part of the polar inputs.
-/
import PolarHeat.IntrinsicResolution
import PolarHeat.PositiveKernel
import PolarHeat.RegularAnalysis

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

theorem Symmetric.laplaceData (s : Symmetric E X) (k : HeatKernel E μ K)
    (a : ∃ x D B r, Walk.Estimates K x D B r) : Nonempty (LaplaceData μ K) := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := k.volume.1
  haveI := s.openPos k.volume
  obtain ⟨D⟩ := Modes.decompose s k.volume
  obtain ⟨d,hd⟩ := D.resolution_of s k.volume k
  exact ⟨{ level := Modes.Rate E X
           fiber := D.Fiber
           resolution := d
           geometry := hd
           invariant := (s.law k.volume).invariant
           kernel := (s.fundamental k).1
           estimates := a }⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {R : ι → PDE.Factor V} {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}

theorem Symmetric.compactHeat (s : Symmetric E X) (k : HeatKernel E μ K)
    (m : RadialMetric R T) (g : GaussianInput T K) (h : CoordinateHeat T R K) :
    Nonempty (CompactHeat T R μ K) := by
  obtain ⟨p⟩ := s.laplaceData k (g.estimates m)
  exact ⟨{ level := p.level
           fiber := p.fiber
           normed := p.normed
           hilbert := p.hilbert
           finite := p.finite
           resolution := p.resolution
           geometry := p.geometry
           invariant := p.invariant
           kernel := p.kernel
           gaussian := g
           equation := h }⟩
end
end PolarHeat.Riemann
