/-
The simultaneous antipode lattice is a square. Transport period lists from subspaces.
-/
import PolarHeat.PositivePeriods
import PolarHeat.Simultaneous

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y : V} {r : ℝ}

namespace Deck

theorem Lock.flat_list {Q : Submodule ℤ V} {i j : ι}
    (h : Lock R L i j) (p : Periods R L Q) : FlatList (Deck.diagonal R i j) := by
  obtain ⟨ho,he⟩ := h.square p
  have hz : axis R i ≠ 0 := by
    intro hz
    exact h.missing (hz.symm ▸ L.zero_mem)
  have hp : 0 < ‖axis R i + axis R j‖ ^ 2 := by
    rw [norm_add_sq_real,h.inner,mul_zero,add_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hz)) (sq_nonneg _)
  have hf := square_two hp rfl (by rw [he] : ‖axis R i - axis R j‖^2 =
    ‖axis R i + axis R j‖^2) ho
  rw [diagonal,← cube_two]
  exact hf.hf.flat_list

theorem within_list {S : Submodule ℝ V} (h : FlatList (periodsIn L S)) :
    FlatList (within L S) := by
  rw [within,inf_comm,← Submodule.map_comap_subtype]
  exact h.include_subspace
end Deck

end
end PolarHeat
