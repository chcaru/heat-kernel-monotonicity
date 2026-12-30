/-
Transport the polar PDE and the logarithmic derivative bound to the new presentation.
-/
import PolarHeat.PullMetricRoots
import PolarHeat.MatchedOperator
import PolarHeat.CoordinateHeat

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

theorem MetricRoots.pull_polar [IsProbabilityMeasure μ] (p : LaplaceData μ K)
    (s : Simple Q) (n : ∀ i, (Q i).a ≠ 0) (u : PolarData L P (onFlat g.T K)) :
    PolarData Λ Q (onFlat (g.pull c r h).T K) := by
  let d := g.pull c r h
  have q := d.central s n
  have sp := p.spectrum d.D
  have hk := p.canonical d.T.S d.M.joining
  have hd (a : ℝ) (ha : 0 < a) : ContDiff ℝ 2 (onFlat g.T K a) := by
    obtain ⟨D,he⟩ := (p.spectrum g.D).expansion
    rw [he _ ha]
    exact (D.spectrum.spatial ha).of_le (by decide)
  have he (t : ℝ) : onFlat d.T K t = onFlat g.T K t ∘ A := rfl
  obtain ⟨a,D,C,b,est⟩ := p.estimates
  obtain ⟨l,hl,hh⟩ := u.localEstimate
  refine ⟨s,pole_germ d.T p.kernel est,fun t ht x => u.positive _ ht (A x),
    ⟨l,hl,hh.pull A (fun _ ht => (hd _ ht).differentiable (by decide))⟩,
    fun _ => off_pole sp p.kernel est,?_,?_⟩
  · intro t ht i x
    apply d.wall hk q i ht
    rw [he]
    exact ((hd t ht).comp A.contDiff).differentiable (by decide) _
  intro t ht x hx
  rw [show onFlat (g.pull c r h).T K t = _ from he t,r.operator (hd _ ht)]
  exact u.equation _ ht _ (r.free hx)
end
end PolarHeat
