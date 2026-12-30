/-
Compute the time exponent in the model space of the actual manifold.
-/
import PolarHeat.RestrictedInterior
import PolarHeat.JacobiDimension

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

omit s k [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X] in
lemma Restricted.half_dimension : exponent Q = (finrank ℝ E : ℝ)/2 := by
  obtain ⟨A,_⟩ := q.initial
  have hh : finrank ℝ q.J.E = finrank ℝ E := A.toLinearEquiv.finrank_eq
  rw [exponent,←q.J.dimension,hh]

omit s k [FiniteDimensional ℝ E] [MeasurableSpace X] [BorelSpace X] in
lemma Restricted.pulse_eq (t : ℝ) (y : V) :
    pulse (exponent Q) t y = t ^ (-(finrank ℝ E : ℝ)/2) *
      exp (-‖y‖^2 / (4*t)) := by
  rw [pulse,heatPhase_eq,q.half_dimension,neg_div]
  congr 2 <;> ring
end
end PolarHeat.Riemann
