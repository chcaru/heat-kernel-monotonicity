/-
After passing to coroot plus pure flat periods, the orthogonal projection to the root span preserves periods in every matched frame.
-/
import PolarHeat.MatchedConnected
import PolarHeat.FullCorootIndex
import PolarHeat.IndependentProjection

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

theorem perpendicular {v : V} (hv : v ∈ (curved Q)ᗮ) : A v ∈ (curved P)ᗮ := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j,rfl⟩ := hw
    obtain ⟨i,rfl⟩ := r.index.surjective j
    have he : ⟪A (Q i).a,A v⟫ = 0 := by
      rw [A.inner_map_map]
      exact hv _ (subset_span (Set.mem_range_self i))
    rcases r.sign i with e|e
    · rwa [e] at he
    rwa [e,inner_neg_left,neg_eq_zero] at he
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
  | smul _ _ _ ha => rw [real_inner_smul_left,ha,mul_zero]

theorem independent [FiniteDimensional ℝ W]
    (e : ∀ x, x ∈ compactPeriods Q Λ ↔ A x ∈ L) :
    IndependentPeriods L (curved P) := by
  intro z hz
  obtain ⟨x,rfl⟩ := A.surjective z
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp ((e _).mpr hz)
  have ha : A v ∈ corootSpan P := r.symm.lower (le_refl (corootSpan P)) hv
  rw [map_add,map_add,starProjection_eq_self_iff.mpr
    (show A v ∈ curved P from coroots_curved P ha),
    ((curved P).starProjection_apply_eq_zero_iff).mpr (r.perpendicular hw.2),add_zero]
  exact (e _).mp (Submodule.mem_sup_left hv)

end JacobiFrame.RootMatch
end
end PolarHeat
