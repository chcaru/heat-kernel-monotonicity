/-
Pull back the weighted Weyl invariance through a signed bijection of roots.
-/
import PolarHeat.MappedRotation
import PolarHeat.MatchedAxes
import PolarHeat.SignedCorootsSet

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
namespace JacobiFrame.RootMatch
variable (r : RootMatch Q P A)
include r

theorem mass_eq {g : W → ℝ} (hg : Function.Even g) : mass P g = mass Q (g ∘ A) := by
  unfold mass
  symm
  refine Fintype.sum_equiv r.index _ _ (fun i => ?_)
  rw [r.mult,Function.comp_apply]
  rcases r.sign i with he|he
  · rw [he]
  rw [he,hg]

theorem weyl (h : Weyl P) : Weyl Q := by
  intro i f hf
  let g := f ∘ A.symm
  have hg : Function.Even g := by
    intro x
    simp [g]
    exact hf _
  let s := (Mirror.mk (P (r.index i)).a 0).linear
  have hs : Function.Even (g ∘ s) := by
    intro x
    simp
    exact hg _
  have hw := h (r.index i) g hg
  rw [r.mass_eq hs,r.mass_eq hg] at hw
  have he : (g ∘ s) ∘ A = f ∘ (Mirror.mk (Q i).a 0).linear := by
    funext v
    have ht : (Mirror.mk (A (Q i).a) 0).linear (A v) = s (A v) := by
      rcases r.sign i with h|h
      · rw [h]
      rw [h,Mirror.swap_normal]
    simp only [Function.comp_apply,g,← ht,Mirror.map_normal,A.symm_apply_apply]
  rw [he] at hw
  simpa [g,Function.comp_def] using hw
end JacobiFrame.RootMatch
end
end PolarHeat
