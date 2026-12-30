/-
Reparametrize a lifted flat by a linear isometry without changing the covering space.
-/
import PolarHeat.PeriodImage

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} {Q : ι → Factor V} {P : κ → Factor W}
open Deck

def FlatLift.pull {Y : Type} [TopologicalSpace Y] {p : Y → X}
    {f : V → X} {g : W → X} {s : X → X}
    (e : FlatLift p g s (periodImage A Λ)) (hf : ∀ v, f v = g (A v)) :
    FlatLift p f s Λ where
  covering := e.covering
  axis := e.axis ∘ A
  continuous := e.continuous.comp A.continuous
  projects v := (e.projects (A v)).trans (hf v).symm
  same v w := by rw [Function.comp_apply,Function.comp_apply,e.same,← map_sub,periodImage_mem]
  through y hy := by
    rw [hf,map_zero] at hy
    obtain ⟨v,hv⟩ := e.through y hy
    obtain ⟨x,rfl⟩ := A.surjective v
    exact ⟨x,hv⟩
  deck := e.deck
  flip := e.flip
  cont_flip := e.cont_flip
  twice := e.twice
  fix := by rw [Function.comp_apply,map_zero,e.fix]
  action := e.action
end
end PolarHeat
