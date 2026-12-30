/-
Retain the midpoint estimates and all sheet expansions after the change of coordinates.
-/
import PolarHeat.MatchedPolar
import PolarHeat.MatchedSheets
import PolarHeat.SheetAnalysis

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Deck

open JacobiFrame
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
variable {M : LocalFlats X L} {T : Transvection M}
    {J : JacobiFrame Q} (c : ∀ v, v ∈ Λ ↔ A v ∈ L) (r : RootMatch Q P A)

open MeasureTheory
open scoped ContDiff
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (g : MetricRoots X P L) {B : J.E ≃ₗᵢ[ℝ] g.D.J.E} (h : Aligned J g.D.J A B)
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ}

open Bridge

namespace Riemann

theorem SheetAnalysis.pull (s : Simple Q) (n : ∀ i, (Q i).a ≠ 0)
    (a : SheetAnalysis g μ K)
    (u : RegularSheets L P (diagWeight K g.T.pole) g.T K) :
    SheetAnalysis (g.pull c r h) μ K := by
  haveI := a.probability
  obtain ⟨p⟩ := a.spectral
  exact SheetAnalysis.assemble a.probability p (g.pull_polar c r h p s n a.polar)
    (a.bridge.pull c) (u.pull c r)

end Riemann
end
end PolarHeat
