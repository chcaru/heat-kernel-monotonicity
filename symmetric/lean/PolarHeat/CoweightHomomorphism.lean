/-
Record the action by coweights as a group homomorphism with its precise kernel.
-/
import PolarHeat.CenterCharacterization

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

def actionHom : L →+ Additive G where
  toFun z := Additive.ofMul ⟨d.isom (hi z.2),(hG _).mpr ⟨z.val,z.2,rfl⟩⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact IsometryEquiv.ext d.zero
  map_add' z w := by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact IsometryEquiv.ext (fun x => (d.add _ (hi z.2) _ (hi w.2) x).symm)

theorem onto_action : Function.Surjective (d.actionHom hi hG) := by
  intro g
  obtain ⟨z,hz,e⟩ := (hG _).mp g.toMul.property
  exact ⟨⟨z,hz⟩,Additive.toMul.injective
    (Subtype.ext (IsometryEquiv.ext (congrFun e.symm)))⟩

theorem ker_action : (Λ.comap L.subtype).toAddSubgroup = (d.actionHom hi hG).ker := by
  ext z
  constructor
  · intro hz
    apply Additive.toMul.injective
    apply Subtype.ext
    exact IsometryEquiv.ext fun x => (d.stabilizes (hi z.2) x).mpr hz
  intro he
  have hh : d.isom (hi z.2) = 1 :=
    congrArg (fun g : Additive G => g.toMul.val) (show d.actionHom hi hG z = 0 from he)
  exact (d.stabilizes (hi z.2) (a 0)).mp (DFunLike.congr_fun hh (a 0))

end CentralAction
end
end PolarHeat.Riemann
