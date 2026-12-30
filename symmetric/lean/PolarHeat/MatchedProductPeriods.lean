/-
The coroot plus pure flat form of the period lattice is independent of root coordinates.
-/
import PolarHeat.ProductPeriods
import PolarHeat.MatchedProjection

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
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)
include r

open Submodule

theorem uncoupled (e : ∀ x, x ∈ compactPeriods Q Λ ↔ A x ∈ L)
    (p : CentralForm P L) : Uncoupled P L := by
  refine le_antisymm ?_ (periods_compact p).sub
  intro z hz
  obtain ⟨x,rfl⟩ := A.surjective z
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp ((e _).mpr hz)
  have ha : A v ∈ corootSpan P := r.symm.lower (le_refl (corootSpan P)) hv
  rw [map_add]
  exact Submodule.add_mem_sup ha ⟨(e _).mp (Submodule.mem_sup_right hw),r.perpendicular hw.2⟩
end JacobiFrame.RootMatch
end
end PolarHeat
