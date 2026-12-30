/-
Obtain a numbered simple system from a connected restricted presentation of a symmetric manifold.
-/
import PolarHeat.ClassifyDiagram
import PolarHeat.IntrinsicProduct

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

open Deck

theorem Realizes.system (r : Realizes X Q Λ) (hc : RootConnected Q) : Dynkin.System Q := by
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  obtain ⟨g,_,_,d,_⟩ := p.presentation h
  exact Dynkin.system d.central g.weyl hc

theorem Realizes.diagram (r : Realizes X Q Λ) (hc : RootConnected Q) :
    ∃ z, Dynkin.Frame Q z ∧ Dynkin.Plan Q z := (r.system hc).classify
end
end PolarHeat.Riemann
