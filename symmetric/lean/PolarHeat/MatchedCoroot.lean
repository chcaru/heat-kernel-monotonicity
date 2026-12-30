/-
Invert the signed matching and transport the absence of extra periods.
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
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)
include r

def symm (r : RootMatch Q P A) : RootMatch P Q A.symm where
  index := r.index.symm
  sign j := by
    obtain ⟨i,rfl⟩ := r.index.surjective j
    rw [r.index.symm_apply_apply]
    rcases r.sign i with e|e
    · left; rw [← e,A.symm_apply_apply]
    right
    apply A.injective
    rw [A.apply_symm_apply,map_neg,e,neg_neg]
  mult j := by
    obtain ⟨i,rfl⟩ := r.index.surjective j
    rw [r.index.symm_apply_apply,r.mult]

theorem coroot (e : ∀ x, x ∈ Λ ↔ A x ∈ L) (he : Λ ≤ corootSpan Q) : L ≤ corootSpan P := by
  intro y hy
  obtain ⟨v,rfl⟩ := A.surjective y
  have ht := r.symm.lower (le_refl (corootSpan P)) (he ((e _).mpr hy))
  exact ht

end JacobiFrame.RootMatch
end
end PolarHeat
