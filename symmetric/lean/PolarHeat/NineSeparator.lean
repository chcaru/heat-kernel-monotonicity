/-
Distinguishing the nine unoriented lines of B3 by integral evaluations.
-/
import PolarHeat.ThreePositiveRoots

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

def separating (f : Fin 3 → V) := f 0 + (4:ℝ) • f 1 + (16:ℝ) • f 2

def marks : Fin 9 → ℕ := ![1,4,16,3,5,15,17,12,20]

lemma marked : Function.Injective marks := by
  have hv : ∀ i j, marks i = marks j → i = j := by decide
  exact fun i j => hv i j

include h in
lemma Data.separated (i : Fin 9) :
    |⟪nine r f i,separating f⟫| = (marks i:ℝ) := by
  fin_cases i <;> norm_num [nine,separating,marks,inner_add_left,inner_sub_left,inner_add_right,
    real_inner_smul_right,h.dual,show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide]

end
end PolarHeat.ClassicalType
