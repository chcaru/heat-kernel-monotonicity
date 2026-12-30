/-
The opposite representative is interior even for the full subgroup cell.
-/
import PolarHeat.SubgroupLine
import PolarHeat.ExtendPast
import PolarHeat.SheetGeometry

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {z ξ : V}

namespace Cutting
variable (h : Cutting L H z ξ)
include h

theorem opposite [FiniteDimensional ℝ V] [DiscreteTopology Q] (hq : Q ≤ H) :
    cutPoint z ξ - z ∈ interior {y | InCell Q y} := by
  have hc : InCell Q (cutPoint z ξ - z) :=
    ⟨Q.zero_mem,fun _ hw => h.near_z.translate.2 _ (h.sub (hq hw))⟩
  have he := h.near_z.eq_dist h.minimizing
  rw [sub_zero] at he
  have hu := h.outside_single hq h.mem h.away (by rw [cost,cell_dist.mp hc,he])
  have hi := hu.open_cell hc
  rw [sub_zero] at hi
  exact mem_interior_iff_mem_nhds.mpr hi

theorem local_line (hq : Q ≤ H) :
    ∀ᶠ s : ℝ in 𝓝 0, InCell Q (cutPoint z ξ + s • (z-ξ)) := by
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr h.range.1) h.left] with s hs
  exact ⟨Q.zero_mem,fun _ hw => (h.line_cell hs.1 hs.2).2 _ (hq hw)⟩

end Cutting
end
end PolarHeat
