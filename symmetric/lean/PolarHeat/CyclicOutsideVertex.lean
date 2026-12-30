/-
A vertex of the first permitted size represents a nontrivial class in the period lattice.
-/
import PolarHeat.CyclicStepSize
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

namespace Frame
variable (h : Frame r e)
include h

lemma vertex_class_zero (s : Finset (Fin n)) : vertex e s ∈ coroots e ↔ n ∣ s.card := by
  let i : Fin n := ⟨0,by have := h.rank; omega⟩
  rw [← Int.natCast_dvd_natCast,← h.modulus _ i]
  have hc := vertex_class e i s
  exact ⟨fun hv => by simpa using (coroots e).add_mem hc hv,
    fun hv => by simpa using (coroots e).sub_mem hv hc⟩

lemma first_size (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (hp : 1 < index e L) (hl : index e L < n) :
    ∃ s : Finset (Fin n), s.card = n/index e L ∧ vertex e s ∈ L ∧ vertex e s ∉ coroots e := by
  obtain ⟨hs,hb⟩ := step_bounds hp hl (h.index_dvd lo hi)
  obtain ⟨s,_,ht⟩ := exists_subset_card_eq (s := univ (α := Fin n)) (n := n/index e L)
    (by rw [card_univ,Fintype.card_fin];omega)
  refine ⟨s,ht,(h.extra lo hi).mpr (by rw [ht]),?_⟩
  rw [h.vertex_class_zero,ht]
  exact fun hd => (show n/index e L < n by omega).not_ge (Nat.le_of_dvd (by omega) hd)

end Frame

end
end PolarHeat.TypeA
