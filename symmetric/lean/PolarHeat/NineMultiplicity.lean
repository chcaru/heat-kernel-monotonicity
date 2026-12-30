/-
The mass of each of the nine unoriented atoms, for arbitrary indexing of the restricted roots.
-/
import PolarHeat.NineSeparator

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

include h

lemma Data.nine_distinct (he : nine r f i = nine r f j ∨ nine r f i = -nine r f j) : i = j := by
  apply marked
  have hu : (marks i:ℝ) = marks j := by
    rw [← h.separated i,← h.separated j]
    rcases he with a|a <;> simp [a]
  exact_mod_cast hu

lemma Data.nine_mult (i : Fin 9) :
    mass R (atom (nine r f i)) = (nineM i:ℝ) := by
  rw [h.nine_sum _ (atom_even _),sum_eq_single i]
  · simp [atom]
  · intro j _ hj
    have he : ¬ (nine r f i = nine r f j ∨ nine r f i = -nine r f j) :=
      fun e => hj (h.nine_distinct e).symm
    simp [atom,he]
  simp

lemma Data.nine_index (hs : Simple R) (i : Fin 9) :
    ∃ j, (nine r f i = (R j).a ∨ nine r f i = -(R j).a) ∧ (R j).m = (nineM i:ℝ) := by
  obtain ⟨j,e,he⟩ := hs.weight _ (show 0 < mass R (atom (nine r f i)) by
    rw [h.nine_mult]; exact_mod_cast nine_pos i)
  exact ⟨j,e,he.symm.trans (h.nine_mult i)⟩

end
end PolarHeat.ClassicalType
