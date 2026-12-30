/-
A root crossing the vertex subset and its complementary set.
-/
import PolarHeat.CyclicFullSpan
import PolarHeat.CentralCutLength

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

open Deck

lemma Family.vertex_touched (h : Family r m e R) (hs : Simple R)
    (hp : 0 < s.card) (hn : s.card < n) :
    ∃ i, touched R (vertex e s) i ∧ 2*‖Deck.part R (vertex e s) i‖^2 = r := by
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨j,hj'⟩ := card_pos.mp (show 0 < sᶜ.card by rw [card_compl,Fintype.card_fin];omega)
  have hj := mem_compl.mp hj'
  have hij : i ≠ j := fun a => hj (a ▸ hi)
  have hw := (h.check hs (witness_test R)).mp (all_witness R) i j
  apply rootWitness.middle h.pos hw (h.length hij)
  rw [inner_sub_left,h.value,h.value,h.entry,h.entry,if_pos hi,if_neg hj]
  ring

end
end PolarHeat.TypeA
