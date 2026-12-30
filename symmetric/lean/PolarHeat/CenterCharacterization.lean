/-
Commutation with all transvections characterizes central translations even among arbitrary maps.
-/
import PolarHeat.FiniteCoweightAction

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q (corootSpan Q) a S)
include d

omit [Fintype ι] [FiniteDimensional ℝ V] in
theorem centralizer (tr : ∀ x y, ∃ e ∈ transvections S, e x = y)
    (f : X → X) :
    (∀ e ∈ transvections S, ∀ x, e (f x) = f (e x)) ↔
      ∃ z ∈ coweights Q, f = d.move z := by
  constructor
  · intro hf
    have hi : ∀ u ∈ connectedIsotropy S (a 0), u (f (a 0)) = f (a 0) := by
      intro u hu
      have hs : connectedIsotropy S (a 0) ⊆
          {v | ∃ e ∈ transvections S, e (a 0) = a 0 ∧ v = e} := connectedComponentIn_subset _ _
      obtain ⟨e,he,h,rfl⟩ := hs hu
      rw [hf _ he,h]
    obtain ⟨z,hz,he⟩ := d.fixed _ hi
    refine ⟨z,hz,funext fun x => ?_⟩
    obtain ⟨g,hg,rfl⟩ := tr (a 0) x
    rw [← hf _ hg,← d.commutes hz hg,d.translates hz,he]
  rintro ⟨z,hz,rfl⟩ g hg x
  exact d.commutes hz hg x

end CentralAction
end
end PolarHeat.Riemann
