/-
Uniform finite distance lists for lifts in a manifold restricted flat.
-/
import PolarHeat.CentralClassMinimum
import PolarHeat.RestrictedInterior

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

open Deck
variable {z v : V}
include q

open Real Geometry Module

omit k [MeasurableSpace X] [BorelSpace X] in
theorem Restricted.class_minimum (hz : z ∈ Λ) :
    let S := {y | y-z ∈ corootSpan Q ∧ InCell (corootSpan Q) y}
    S.Finite ∧ ∀ x, InCell (corootSpan Q) x →
      IsLeast ((fun y => ‖x-y‖^2/2) '' S) (cost (corootSpan Q) z x) := by
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  haveI := g.discrete
  exact hc.central.class_minimum g.weyl hz
end
end PolarHeat.Riemann
