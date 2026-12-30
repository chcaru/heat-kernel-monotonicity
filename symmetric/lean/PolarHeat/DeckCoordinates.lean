/-
The deck group acts by ordinary translations on the Euclidean factor and by its own center on each curved factor.
-/
import PolarHeat.DeckGroup
import PolarHeat.UniversalShapes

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

theorem flat_shift {z : V} (hz : z ∈ coweights Q) (x : (curved Q)ᗮ) :
    let u := m.leaf (flatIndex Q Λ)
    u.action.move ((curved Q)ᗮ.orthogonalProjectionOnto z) (u.axis x) =
      u.axis (x+(curved Q)ᗮ.orthogonalProjectionOnto z) :=
  (m.leaf (flatIndex Q Λ)).action.chart _ (project_weight _ hz) x

theorem shifts {f : m.Space → m.Space} (hf : Continuous f)
    (hp : ∀ x, m.map (f x) = m.map x) :
    ∃ z ∈ Λ, ∀ i : Index Q Λ, ∀ x, f x i =
      (m.leaf i).action.move (i.val.orthogonalProjectionOnto z) (x i) := by
  obtain ⟨z,hz,rfl⟩ := (m.deck f).mp ⟨hf,hp⟩
  exact ⟨z,hz,fun _ _ => rfl⟩

theorem center_coordinate (i : Index Q Λ) :
    let u := m.leaf i
    ∃ e : (coweights (rootsIn Q i.val) ⧸ (corootSpan (rootsIn Q i.val)).comap
         (coweights (rootsIn Q i.val)).subtype) ≃+ Additive (CentralAction.centerGroup u.symmetry),
      ∀ z : coweights (rootsIn Q i.val), ∀ x, (e (((corootSpan (rootsIn Q i.val)).comap
        (coweights (rootsIn Q i.val)).subtype).mkQ z)).toMul.val x = u.action.move z x :=
  (m.leaf i).action.center_quotient ((m.leaf i).mirrors.transitive (m.leaf i).cover.upstairs)

end CompactModel
end
end PolarHeat.Riemann
