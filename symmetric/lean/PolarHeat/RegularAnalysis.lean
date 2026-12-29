/-
Explicit inputs for the heat analysis on the space and its factors.
-/
import PolarHeat.CoordinateHeat
import PolarHeat.GaussianInput

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable [FiniteDimensional ℝ V]

/-- Input from compact heat theory. The resolution and its Dirichlet
form here include no conclusions about good times or the period lattice. -/
structure CompactHeat (T : Transvection M) (R : ι → Factor V)
    [MeasurableSpace X] (μ : Measure X) (K : ℝ → X → X → ℝ) where
  level : Type
  fiber : level → Type
  [normed : ∀ i, NormedAddCommGroup (fiber i)]
  [hilbert : ∀ i, InnerProductSpace ℂ (fiber i)]
  [finite : ∀ i, FiniteDimensional ℂ (fiber i)]
  resolution : Resolution K fiber
  geometry : resolution.Geometry μ
  invariant : Walk.Invariant μ
  kernel : Walk.Kernel μ K
  gaussian : GaussianInput T K
  equation : CoordinateHeat T R K

def RegularAnalysis (X : Type) [MetricSpace X] :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    (g : MetricRoots X R L), CentralForm R L →
    ∃ (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X)
      (_ : IsProbabilityMeasure μ) (K : ℝ → X → X → ℝ), Nonempty (CompactHeat g.T R μ K)

attribute [local instance] CompactHeat.normed CompactHeat.hilbert CompactHeat.finite

def CompactHeat.laplace [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (p : CompactHeat T R μ K) (d : RadialMetric R T) : LaplaceData μ K where
  level := p.level
  fiber := p.fiber
  resolution := p.resolution
  geometry := p.geometry
  invariant := p.invariant
  kernel := p.kernel
  estimates := p.gaussian.estimates d

theorem RegularAnalysis.standard [CompactSpace X] (a : RegularAnalysis X) : StandardAnalysis X := by
  intro V m b d ι i R L g q
  obtain ⟨u,v,μ,j,K,⟨p⟩⟩ := a g q
  exact polar_analysis g q (p.laplace g.D) p.gaussian.localLog p.equation
end
end PolarHeat
