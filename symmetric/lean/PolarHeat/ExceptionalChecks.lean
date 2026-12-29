/-
Direct finite tests for Cartan coordinates, root orbits, and first-weight orbits. Positions are numbered from zero.
-/
import PolarHeat.ExceptionalTable

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section




variable {n : ℕ} {l m : Row n} {i j : Fin n} {B : List (Row n)}

/-- E diagram: 0--2--3--...--(n-1) with 1 attached to 3. -/
def bond (i j : ℕ) : Bool :=
  (i == 0 && j == 2) || (i == 1 && j == 3) || (2 ≤ i && i+1 == j)

def cartan (i j : Fin n) : ℤ :=
  if i=j then 2 else if bond i j || bond j i then -1 else 0

def dynkin (l : Row n) (i : Fin n) := (List.ofFn (fun j => cartan i j*l j)).sum

def move (l : Row n) (i : Fin n) : Row n :=
  fun j => if j=i then l j - dynkin l i else l j

def signedRows (B : List (Row n)) := B ++ B.map (fun l => -l)

def Stable (B : List (Row n)) : Prop := ∀ l ∈ B, ∀ i, move l i ∈ B

def Raises (B : List (Row n)) (t : Row n) : Prop :=
  ∀ l ∈ B, l = t ∨ ∃ i,dynkin l i < 0

instance (B : List (Row n)) : Decidable (Stable B) := by unfold Stable; infer_instance
instance (B : List (Row n)) (t : Row n) : Decidable (Raises B t) := by
  unfold Raises; infer_instance
end
end PolarHeat.Exceptional
