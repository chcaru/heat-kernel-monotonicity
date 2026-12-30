/-
The proper intermediate cyclic forms of type A.
-/
import PolarHeat.CyclicTouched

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

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Family.cut_row (h : Family r m e R) (p : CentralForm R L)
    (hp : 1 < index e L) (hl : index e L < n) (he : n = 4 → index e L ≠ 2) :
    let k := n/index e L
    CutRow R L (coroots e) (r*((k:ℝ)*((n:ℝ)-k)/n)) r := by
  dsimp
  have b := h.model p
  have hd := h.index_dvd b.lo b.hi
  obtain ⟨ha,hb⟩ := step_bounds hp hl hd
  have hg := proper_gap (show 4 ≤ n by omega) hp hl hd he
  have hs := p.toSimple
  obtain ⟨s,hs',hz⟩ := h.shortest_vertex b.lo b.hi hp hl
  obtain ⟨i,hi,hi'⟩ := h.vertex_touched (s := s) hs (by omega) (by omega)
  refine ⟨?_,lt_mul_of_one_lt_right h.pos hg,_,i,hz,hi,?_,hi'⟩
  · rw [Deck.compact_of_full (h.full_span hs),h.lattice hs]
  rw [h.norm,hs']
  have := h.size
  field_simp

end
end PolarHeat.TypeA
