/-
Meaning of a row in the central quotient table, with B denoting twice the squared normal length.
-/
import PolarHeat.FullCorootIndex
import PolarHeat.CoupledPoint
import PolarHeat.IntegerRoots

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

def CutRow (R : ι → Factor V) (L H : Submodule ℤ V) (Z B : ℝ) : Prop :=
  compactPeriods R L ≤ H ∧ B < Z ∧ ∃ (z : V) (i : ι),
    Outside L H z ∧ touched R z i ∧ ‖z‖^2 = Z ∧ 2*‖Deck.part R z i‖^2 = B

omit [Fintype ι] in
lemma touched_axis (he : (R i).a = a ∨ (R i).a = -a) (hv : ⟪a,z⟫ = 1) :
    touched R z i ∧ 2*‖Deck.part R z i‖^2 = 2 / ‖a‖^2 := by
  have hn : a ≠ 0 := by rintro rfl; simp at hv
  have hp := norm_pos_iff.mpr hn
  have hh : ‖(‖a‖^2)⁻¹ • a‖^2 = 1/‖a‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  rcases he with he|he <;> simp [touched,Deck.part,Deck.axis,he,hv,hh] <;> ring
end
end PolarHeat
