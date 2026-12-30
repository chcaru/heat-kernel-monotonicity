/-
Change coordinates in the bridge and off-cut estimates for arbitrary translated sheets.
-/
import PolarHeat.PullMetricRoots
import PolarHeat.MatchedNearest
import PolarHeat.MatchedOffCut
import PolarHeat.RegularMidpoints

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
variable
    (g : MetricRoots X P L) {B : J.E ≃ₗᵢ[ℝ] g.D.J.E} (h : Aligned J g.D.J A B)
    [MeasurableSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ}

open Bridge
variable {wt : ℝ → ℝ}

include c in
theorem BridgeInput.pull (u : BridgeInput T μ K wt) : BridgeInput (T.pull c) μ K wt where
  weight := u.weight
  bounds := u.bounds
  half x v w := by
    have he : pathIn (T.pull c).chart x v w = pathIn T.chart (A x) (A v) (A w) := by
      funext s
      simp [pathIn,Transvection.pull]
    rw [he]
    exact u.half _ _ _

include r in
omit [MeasurableSpace X] in
theorem RegularSheets.pull (h : RegularSheets L P wt T K) :
    RegularSheets Λ Q wt (T.pull c) K := by
  intro z x hx hs
  have hm := hx.matched c
  have hu := matched_single c hs
  rw [map_sub] at hm hu
  have hv := h (A z) (A x) hm hu
  rw [← map_sub,A.norm_map] at hv
  have he : translated K (T.pull c).pole (T.pull c).chart z =
      fun t => (translated K T.pole T.chart (A z) t) ∘ A := by
    funext t y
    simp [translated,Transvection.pull]
  rw [he]
  exact hv.pull r
end
end PolarHeat
