/-
Every term of the correction in the cancelling edge calculation.
-/
import PolarHeat.NormalShiftSum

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

def nineCorrection : Fin 9 → ℝ := ![-9/2,9,9,-9,0,-9,0,0,9/2]

lemma correction_entry (i : Fin 9) (r : ℝ) :
    (nineM i:ℝ)/2 * nineSlope i * (3/r * nineValue i) / (nineValue i)^2 =
      nineCorrection i / r := by
  fin_cases i <;> norm_num [nineValue,nineSlope,nineM,nineCorrection] <;> ring

include h in
theorem Data.mixed_values (hs : Simple R) :
    ∃ e : Fin 9 ≃ ι, ∀ i, (nine r f i = (R (e i)).a ∨ nine r f i = -(R (e i)).a) ∧
      (R (e i)).m = (nineM i:ℝ) ∧
      mixedTerm R (point f 1 2) (direction f 1 2) (e i) = nineCorrection i / r := by
  obtain ⟨e,he⟩ := h.nine_equiv hs
  refine ⟨e,fun i => ⟨(he i).1,(he i).2,?_⟩⟩
  rw [mixedTerm,(he i).2,h.total_eq hs,real_inner_smul_right,← correction_entry i,
    ← (h.nine_foot i).1,← (h.nine_foot i).2]
  rcases (he i).1 with a|a <;> simp [a]

end
end PolarHeat.ClassicalType
