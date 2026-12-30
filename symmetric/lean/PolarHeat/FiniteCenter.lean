/-
Count central classes by representatives and obtain finiteness in full rank.
-/
import PolarHeat.CentralSubgroups
import PolarHeat.FullCentralLattice
import PolarHeat.FullCorootIndex

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable {P : Submodule ℤ V}

variable {τ : Type} {w : τ → V}

def classes (tr : Transversal P L w) : τ ≃ (P ⧸ L.comap P.subtype) := by
  let f := fun i => (L.comap P.subtype).mkQ (⟨w i,tr.periods i⟩ : P)
  refine Equiv.ofBijective f ⟨fun i j he => tr.unique i j ?_,fun b => ?_⟩
  · exact (Submodule.Quotient.eq (L.comap P.subtype)).mp he
  obtain ⟨v,rfl⟩ := (L.comap P.subtype).mkQ_surjective b
  obtain ⟨i,hi⟩ := tr.complete v v.property
  exact ⟨i,((Submodule.Quotient.eq (L.comap P.subtype)).mpr
    (show v - (⟨w i,tr.periods i⟩ : P) ∈ L.comap P.subtype from hi)).symm⟩

theorem finite_center [Fintype ι] [FiniteDimensional ℝ V] (f : Arrangement R)
    (hc : Deck.curved R = ⊤) : Finite (Center R) := by
  haveI := discrete_full hc (le_refl (coweights R))
  obtain ⟨τ,_,w,tr⟩ := Deck.coroot_transversal (central f) hc
  exact Finite.of_surjective _ (classes tr).surjective

end Alcove

end
end PolarHeat.Harmonic
