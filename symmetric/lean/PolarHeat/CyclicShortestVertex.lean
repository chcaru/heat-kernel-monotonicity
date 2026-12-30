/-
A vertex with k selected entries is shortest outside the coroot lattice when k is the stride.
-/
import PolarHeat.CyclicOutsideComparison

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

theorem Frame.shortest_vertex (h : Frame r e) (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (hp : 1 < index e L) (hl : index e L < n) :
    ∃ s : Finset (Fin n), s.card = n/index e L ∧ Outside L (coroots e) (vertex e s) := by
  obtain ⟨s,hs,hu,hv⟩ := h.first_size lo hi hp hl
  obtain ⟨z,hz⟩ := outside_exists lo (fun hh => hv (hh hu))
  have hc : InCell (coroots e) z := cell_iff.mpr fun _ => hz.bound
  obtain ⟨t,ht,hn,rfl⟩ := h.subset_value (hi hz.mem) (h.q_width hc) hz.nonzero
  refine ⟨s,hs,lo,hu,hv,fun w hw hm => le_trans ?_ (hz.minimal w hw hm)⟩
  have ha := h.outside_lower lo hi hz.mem ht hn
  rw [h.norm,hs]
  convert! ha using 1
  have := h.size
  field_simp

end
end PolarHeat.TypeA
