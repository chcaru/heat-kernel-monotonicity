/-
The full deck group is the additive group of periods modulo coroots.
-/
import PolarHeat.UniversalDeck
import PolarHeat.CoweightQuotient

open Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE Harmonic Harmonic.Alcove
variable {X : Type} [MetricSpace X] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type} {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Manifold Bundle Deck
open scoped Manifold
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [Fintype ι] [FiniteDimensional ℝ V]

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CompactModel
variable (m : CompactModel X Q Λ)
attribute [local instance] CompactModel.metric MarkedProduct.metric
attribute [local instance] UniversalLeaf.metric

def deckGroup : Subgroup (m.Space ≃ᵢ m.Space) where
  carrier := {g | ∀ x, m.map (g x) = m.map x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh x => (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x => by
    rw [← hg (g⁻¹ x),IsometryEquiv.apply_inv_self]

theorem quotient :
    ∃ e : (Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃+ Additive m.deckGroup,
      ∀ z : Λ, ∀ x, (e (((corootSpan Q).comap Λ.subtype).mkQ z)).toMul.val x = m.move z x := by
  apply m.center.quotient_action (included m.central)
  intro f
  exact ⟨fun h => (m.deck f).mp ⟨f.continuous,h⟩,fun h => ((m.deck f).mpr h).2⟩

end CompactModel
end
end PolarHeat.Riemann
