/-
A group isomorphism with the quotient of the translation lattice by the period relation.
-/
import PolarHeat.CoweightHomomorphism

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q Λ a S) {L : Submodule ℤ V} {G : Subgroup (X ≃ᵢ X)}
    (hi : L ≤ coweights Q) (hG : ∀ f : X ≃ᵢ X,
      f ∈ G ↔ ∃ z ∈ L, (f : X → X) = d.move z)

open QuotientAddGroup

include hi hG in
theorem quotient_action :
    ∃ e : (L ⧸ Λ.comap L.subtype) ≃+ Additive G,
      ∀ z : L, ∀ x, ((e ((Λ.comap L.subtype).mkQ z)).toMul.val) x = d.move z x := by
  let e := (quotientAddEquivOfEq (d.ker_action hi hG)).trans
    (quotientKerEquivOfSurjective _ (d.onto_action hi hG))
  refine ⟨e,fun z x => ?_⟩
  change ((e (z : L ⧸ (Λ.comap L.subtype).toAddSubgroup)).toMul.val) x = _
  unfold e
  rw [AddEquiv.trans_apply,quotientAddEquivOfEq_mk]
  rfl

end CentralAction
end
end PolarHeat.Riemann
