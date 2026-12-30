/-
A nonzero root in an even system of representatives gives a concrete index for the cut.
-/
import PolarHeat.CentralCutRow

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE Deck

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L H : Submodule ℤ V}
    {z ξ a : V} {i : ι} {Z B : ℝ}

def rootWitness (R : ι → Factor V) (v : V) :=
  v = 0 ∨ ∃ i, (R i).a = v ∨ (R i).a = -v

omit [Fintype ι] [InnerProductSpace ℝ V] in
lemma witness_test (R : ι → Factor V) : RootTest (rootWitness R) := by
  refine ⟨.inl rfl,fun x => ?_⟩
  simp only [rootWitness,neg_neg,neg_eq_zero,or_comm]

omit [Fintype ι] [InnerProductSpace ℝ V] in
lemma all_witness (R : ι → Factor V) (i : ι) : rootWitness R (R i).a :=
  Or.inr ⟨i,Or.inl rfl⟩

omit [Fintype ι] in
theorem rootWitness.part (ha : rootWitness R a) (hv : ⟪a,z⟫ = 1) :
    ∃ i, touched R z i ∧ 2*‖Deck.part R z i‖^2 = 2 / ‖a‖^2 := by
  rcases ha with hz|⟨i,hi⟩
  · simp [hz] at hv
  exact ⟨i,touched_axis hi hv⟩
end
end PolarHeat
