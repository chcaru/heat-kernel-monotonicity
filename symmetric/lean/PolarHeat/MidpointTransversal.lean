/-
Produce the finite cover separating antipodal periods using compactness upstairs.
-/
import PolarHeat.DoubledTransversal
import PolarHeat.IntrinsicUpstairs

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
theorem Restricted.midpoint_transversal :
    ∃ (τ : Type) (_ : Fintype τ) (W : τ → V), Transversal Λ (Bisector.doubled Q Λ) W := by
  obtain ⟨g,_,_,hc,_,_⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨τ,_,w,tr,_⟩ := Deck.sheets hc.central
  obtain ⟨Y,_,_,_,p,sy,c,R,⟨d⟩⟩ := q.period_cover s le_sup_left tr
  haveI := sy.compact
  obtain ⟨r,hr⟩ := q.lift_presentation c d
  obtain ⟨b,-,hb,-,-,ht⟩ := r.presentation sy
  exact Bisector.transversal hc.central b.M b.T
end
end PolarHeat.Riemann
