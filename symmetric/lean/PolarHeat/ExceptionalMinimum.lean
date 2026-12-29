/-
Integer certificates for the least diagonal and least root column sum of the E tables.
-/
import PolarHeat.IrreducibleTable

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section


variable {n : ℕ}


def column (B : List (Row n)) (i : Fin n) := (B.map fun l => l i).sum

structure Best (T : Table n) : Prop where
  least : ∀ i,T.M T.first T.first ≤ T.M i i
  cost : ∀ i,column T.roots T.first ≤ column T.roots i
  equality : ∀ i,T.M T.first T.first = T.M i i → i = T.first ∨ i = T.second
  second : -(T.M T.second) ∈ T.waves

set_option maxHeartbeats 3000000 in
theorem best6 : Best E6 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem best7 : Best E7 := by
  constructor <;> decide +kernel

set_option maxHeartbeats 3000000 in
theorem best8 : Best E8 := by
  constructor <;> decide +kernel

theorem best (t : ESeries n) : Best t.table := by
  cases t
  · exact best6
  · exact best7
  exact best8
end
end PolarHeat.Exceptional
