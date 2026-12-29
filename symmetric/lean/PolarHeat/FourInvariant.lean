/-
Preservation of the weighted root datum on the scaled checkerboard.
-/
import PolarHeat.FourSwaps
import PolarHeat.FourSigns
import PolarHeat.TrialityAction

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE.Four
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {u v w z x A B C D : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {m : Mirror V} {T : V ≃ₗᵢ[ℝ] V} {g : V → ℝ}


lemma Action.orbits (h : Action T A B C D) (hg : Function.Even g) :
    short A B C D (g ∘ T) = short A B C D g ∧ long A B C D (g ∘ T) = long A B C D g := by
  cases h with
  | first e f h i => exact ⟨short_first hg e f h i,long_first hg e f h i⟩
  | last e f h i => exact ⟨short_last hg e f h i,long_last hg e f h i⟩
  | middle e f h i => exact ⟨short_middle hg e f h i,long_middle hg e f h i⟩
  | endSwap e f h i => exact ⟨short_endSwap hg e f h i,long_endSwap hg e f h i⟩
  | half e f h i => exact ⟨short_half hg e f h i,long_half hg e f h i⟩

lemma ListData.invariant (h : ListData R A B C D) (ht : Action T A B C D) :
    InvariantMass R T := by
  obtain ⟨s,l,-,-,he⟩ := h
  intro g hg
  rw [he _ (even_comp hg T),he _ hg,(ht.orbits hg).1,(ht.orbits hg).2]
end
end PolarHeat.PDE.Four
