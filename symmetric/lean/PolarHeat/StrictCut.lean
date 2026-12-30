/-
A strict cut is always available outside the subgroup. Equality forces two isolated equal-radius factors.
-/
import PolarHeat.TwoComponents

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Coupling
variable (hz : Outside L (singlesAndPairs R L) z)
include hz

variable [FiniteDimensional ℝ V] (hf : curved R = ⊤) (p : CentralForm R L)
include hf p

theorem strict : ∃ i, touched R z i ∧ 2 * ‖part R z i‖^2 < ‖z‖^2 := by
  by_contra! h
  have ht : Tight R z := h
  have b := p.periods
  have hc := cell_labels b hz.mem (short_coset hz p)
  obtain ⟨i,hi⟩ := active hz
  obtain ⟨j,hj,hn⟩ := outside hz hf i
  have hu := b.isolated_of_pair ht hc hi hj hn
  have hv := b.isolated_of_pair ht hc hj hi (fun e => hn e.rev)
  obtain ⟨he,he'⟩ := b.tight_pair ht hi hj (orthogonal hn)
  rw [hi.length hc,hj.length hc,b.length,b.length] at he'
  have hm : EqualRadius R i j :=
    ⟨fun e => hn (e ▸ linked.refl R _),hu,hv,inv_injective he'⟩
  exact hz.away (Submodule.subset_span
    ⟨hz.mem,Or.inr ⟨i,j,hm,_,_,hi.value hc,hj.value hc,he⟩⟩)

end Coupling
end
end PolarHeat.Deck
