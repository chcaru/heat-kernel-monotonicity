/-
The four groups in the manuscript cancel for every metric scale.
-/
import PolarHeat.NineCorrection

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

open Stratum

theorem correction_groups (r : ℝ) :
    (∑ i, nineCorrection i / r) = -18/r + (9/2)/r - (9/2)/r + 18/r := by
  norm_num [Fin.sum_univ_succ,nineCorrection]
  ring

include h in
lemma Data.zero_sum (hs : Simple R) : shift R (point f 1 2) (direction f 1 2) = 0 := by
  obtain ⟨e,he⟩ := h.mixed_values hs
  apply neg_eq_zero.mp
  rw [shift_as_sum,← Equiv.sum_comp e]
  simp_rw [fun i => (he i).2.2]
  rw [correction_groups]
  ring

end
end PolarHeat.ClassicalType
