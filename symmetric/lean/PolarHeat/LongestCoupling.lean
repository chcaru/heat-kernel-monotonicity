/-
Select a longest root over all active blocks and retain a strictly positive cut parameter.
-/
import PolarHeat.StrictCut
import PolarHeat.ActiveShell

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

def Longest (R : ι → Factor V) (z : V) (i : ι) : Prop :=
  touched R z i ∧ ∀ j k, touched R z k → linked R k j → ‖(R j).a‖ ≤ ‖(R i).a‖

theorem Longest.minimal (hi : Longest R z i) (p : Periods R L Q) (hc : CentralValues R z)
    (hj : touched R z j) : ‖part R z i‖ ^ 2 ≤ ‖part R z j‖ ^ 2 := by
  rw [hi.1.length hc,hj.length hc,p.length,p.length]
  have hp := norm_pos_iff.mpr (p.nz j)
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le (hi.2 j j hj (linked.refl _ _)) 2)

theorem Coupling.selection [Fintype ι] [FiniteDimensional ℝ V]
    (hz : Outside L (singlesAndPairs R L) z) (hf : curved R = ⊤)
    (p : CentralForm R L) (hw : Weyl R) :
    ∃ i, Longest R z i ∧ 2 * ‖part R z i‖^2 < ‖z‖^2 := by
  obtain ⟨i,hi⟩ := longest (Dynkin.arrangement p hw) (active hz)
  obtain ⟨j,hj,hl⟩ := strict hz hf p
  have hm := Longest.minimal hi p.periods (cell_labels p.periods hz.mem (short_coset hz p)) hj
  exact ⟨i,hi,lt_of_le_of_lt (by gcongr) hl⟩

end
end PolarHeat.Deck
