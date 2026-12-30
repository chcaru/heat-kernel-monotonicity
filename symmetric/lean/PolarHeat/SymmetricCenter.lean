/-
The center on a simply connected factor as an additive group, including its exact action and order finiteness.
-/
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

variable {a : V → X} {S : X → X ≃ᵢ X}

namespace CentralAction
variable (d : CentralAction Q (corootSpan Q) a S)
    (tr : ∀ x y, ∃ e ∈ transvections S, e x = y)
include d tr

abbrev centerGroup (S : X → X ≃ᵢ X) :=
  Subgroup.centralizer (transvections S : Set (X ≃ᵢ X))

theorem center_iff (f : X ≃ᵢ X) :
    f ∈ centerGroup S ↔ ∃ z ∈ coweights Q, (f : X → X) = d.move z := by
  rw [← d.centralizer tr]
  exact ⟨fun h e he x => DFunLike.congr_fun (h e he) x,
    fun h e he => IsometryEquiv.ext (h e he)⟩

theorem center_quotient :
    ∃ e : (coweights Q ⧸ (corootSpan Q).comap (coweights Q).subtype) ≃+
        Additive (centerGroup S),
      ∀ z : coweights Q, ∀ x, (e (((corootSpan Q).comap
        (coweights Q).subtype).mkQ z)).toMul.val x = d.move z x :=
  d.quotient_action le_rfl (d.center_iff tr)

theorem finite_center [Fintype ι] [FiniteDimensional ℝ V] (hc : curved Q = ⊤) :
    Finite (centerGroup S) := by
  let f := fun g : centerGroup S => (g.val : X → X)
  have he : Function.Injective f := fun _ _ eq => Subtype.ext (IsometryEquiv.ext (congrFun eq))
  have hf : (Set.range f).Finite := by
    apply (d.finite_image hc).subset
    rintro _ ⟨g,rfl⟩
    obtain ⟨z,hz,e⟩ := (d.center_iff tr g).mp g.property
    exact ⟨z,hz,e.symm⟩
  haveI := hf.to_subtype
  exact Finite.of_injective (Set.rangeFactorization f) (Set.rangeFactorization_injective.mpr he)

end CentralAction
end
end PolarHeat.Riemann
