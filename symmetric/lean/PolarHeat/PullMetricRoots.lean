/-
All metric root axioms in matched coordinates, including oriented wall rotations.
-/
import PolarHeat.PullRadialMetric
import PolarHeat.MatchedWeyl
import PolarHeat.PeriodSandwich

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

def MetricRoots.pull (g : MetricRoots X P L) {B : J.E ≃ₗᵢ[ℝ] g.D.J.E}
    (h : Aligned J g.D.J A B) : MetricRoots X Q Λ where
  M := g.M.pull c
  T := g.T.pull c
  complete := g.T.pull_complete c g.complete
  D := g.D.pull c r h
  rot i := by
    apply Rotation.pre (A := A) (f := g.T.chart)
    rcases r.signed_axis i with he|he
    · rw [he]
      exact g.rot _
    rw [he]
    apply (g.rot _).other g.T.mem
    rw [Deck.axis,smul_smul,← div_eq_mul_inv]
    exact g.coroot_period _
  weyl := r.weyl g.weyl
end
end PolarHeat
