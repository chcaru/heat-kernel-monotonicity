/-
The half representative lies strictly inside the corresponding minimizing cell.
-/
import PolarHeat.ExtendPast
import PolarHeat.CorootCoordinates

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic Harmonic.Alcove

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

open Submodule
variable [FiniteDimensional ℝ V] {S : Submodule ℝ V}

omit [FiniteDimensional ℝ V] in
theorem half_single (h : InCell L x) : Single L (mid x) := by
  have hc : InCell L (mid x) := h.smul (by norm_num)
  refine ⟨0,hc,fun w hw => ?_⟩
  have he := (hc.nearest_iff hw.1).mp hw
  rw [mid,real_inner_smul_left] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
    linarith [cell_iff.mp h _ hw.1,sq_nonneg ‖w‖]))

theorem half_interior [DiscreteTopology L] (h : InCell L x) :
    mid x ∈ interior {u | InCell L u} := by
  have hc : InCell L (mid x) := h.smul (by norm_num)
  have he := (half_single h).open_cell hc
  rw [sub_zero] at he
  exact mem_interior_iff_mem_nhds.mpr he

theorem project_cell (S : Submodule ℝ V) (h : InCell (corootSpan R) x) :
    InCell (corootSpan (rootsIn R S)) (S.orthogonalProjectionOnto x) := by
  rw [cell_iff]
  intro y hy
  rw [real_inner_comm,inner_orthogonalProjectionOnto_eq_of_mem_left,real_inner_comm]
  exact cell_iff.mp h _ (coroot_subtype hy)

end
end PolarHeat.Deck
