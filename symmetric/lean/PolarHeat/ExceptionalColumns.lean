/-
Check that the column totals of positive roots are twice the inverse-Cartan row sums.
-/
import PolarHeat.ExceptionalResidues

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Table

def rowSum (T : Table n) (i : Fin n) : ℤ := (List.ofFn (T.M i)).sum

def Balanced (T : Table n) : Prop :=
  ∀ i, column T.roots i * T.δ = 2 * T.rowSum i

instance (T : Table n) : Decidable T.Balanced := by unfold Balanced; infer_instance

set_option maxHeartbeats 3000000 in
theorem balanced (t : ESeries n) : t.table.Balanced := by
  cases t <;> decide +kernel

theorem row_sum (T : Table n) (i : Fin n) : T.rowSum i = ∑ j,T.M i j := by
  rw [rowSum,List.sum_ofFn]

end Table

end
end PolarHeat.Exceptional
