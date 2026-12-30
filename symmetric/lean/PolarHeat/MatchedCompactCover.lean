/-
Track the compact intermediate subgroup across an isometric reparametrization of both period lattices.
-/
import PolarHeat.MatchedProductPeriods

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

theorem compact_match {D : Submodule ℤ W}
    (e : ∀ x, x ∈ compactPeriods Q Λ ↔ A x ∈ L)
    (ee : ∀ x, x ∈ Λ ↔ A x ∈ D) (p : CentralForm P L)
    (lo : L ≤ D) : L = compactPeriods P D := by
  have h := r.uncoupled e p
  refine le_antisymm ((show L = compactPeriods P L from h).le.trans
    (sup_le_sup le_rfl (inf_le_inf lo le_rfl))) (sup_le p.lower ?_)
  intro z hz
  obtain ⟨x,rfl⟩ := A.surjective z
  apply (e x).mp
  apply Submodule.mem_sup_right
  exact ⟨(ee x).mpr hz.1, by
    have hv := r.symm.perpendicular hz.2
    rwa [LinearIsometryEquiv.symm_apply_apply] at hv⟩
end JacobiFrame.RootMatch
end
end PolarHeat
