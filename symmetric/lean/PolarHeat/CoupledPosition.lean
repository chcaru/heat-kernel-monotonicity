/-
The chosen cut satisfies every geometric assertion, without restrictions on the center's type.
-/
import PolarHeat.CoupledLocation
import PolarHeat.CellInterior
import PolarHeat.CoweightLattice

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

theorem Longest.location [Fintype ι] [FiniteDimensional ℝ V] [DiscreteTopology ↥L]
    (hi : Longest R z i) (p : CentralForm R L) (hw : Weyl R)
    (hz : Outside L H z) (hq : corootSpan R ≤ H)
    (hl : 2*‖part R z i‖^2 < ‖z‖^2) :
    Location R L H z i := by
  haveI := Deck.discrete_subgroup p.lower
  have h := p.periods.cut hz hq hi.1 hl
  have hc := p.periods.central hz hq
  have he := h.near_z.eq_dist h.minimizing
  rw [sub_zero] at he
  have hb := Harmonic.Alcove.simply (Dynkin.arrangement p hw)
  obtain ⟨h₁,h₂⟩ := hi.wall p.periods h hq
  refine ⟨h,h.transverse,(hi.1.length hc).trans (p.periods.length i),
    h.strict_ratio (p.periods.nonzero hi.1),average R z i,?_,h₁,h₂,h.minimizing,
    h.near_z.translate,he,h.opposite hq,
    fun w h' => ⟨hz.bound h',hz.half_bound h.twice h.orth h'⟩,
    fun _ => h.unique_outside,fun _ h' => h.inside_derivative hq h',
    fun w _ => centralList.finite _ _,?_⟩
  · exact hb.strip_bound ⟨(corootSpan R).zero_mem,
      fun _ h' => h.transverse_cell.2 _ (hq h')⟩
  filter_upwards [h.local_line hq] with s hs
  exact ⟨hs,fun _ h' => centralList.minimum p hw h' hs⟩

end
end PolarHeat.Deck
