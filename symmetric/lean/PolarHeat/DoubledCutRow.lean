/-
The full C family in rank three and higher.
-/
import PolarHeat.SignedTouchedPair

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Family.double_cut (h : Family r s l m f R) (p : CentralForm R L)
    (hn : 2 ≤ n) (hl : 0 < l) (he : L = half f) :
    CutRow R L (cube f) (r*((n:ℝ)+1)/4) (r/2) := by
  have d := h.model p
  obtain ⟨z,hz,hz'⟩ := d.shortest (he.symm ▸ h.half_out)
  rw [inf_eq_right.mpr (d.doubled hl)] at hz
  obtain ⟨i,hi,hw⟩ := h.double_touched p.toSimple hl hz'
  refine ⟨?_,?_,z,i,hz,hi,h.spin_length hz',hw⟩
  · rw [Deck.compact_of_full (h.full_span p.toSimple),h.lattice p.toSimple,base,if_pos hl]
  have hr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [h.positive]

end
end PolarHeat.ClassicalType
