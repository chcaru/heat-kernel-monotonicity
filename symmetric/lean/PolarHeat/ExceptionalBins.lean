/-
Check the complete multisets of integer heights, including zero, by sorting the positive-root rows.
-/
import Mathlib.Data.List.Sort
import PolarHeat.ExceptionalCentralValues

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

namespace Ray
variable {v : Ray n} (f : Frame r a w) (h : v.Valid T)

def bins (e : Ray n) (T : Table n) := List.insertionSort (· ≤ ·) (T.roots.map e.pairing)

set_option maxHeartbeats 2000000 in
theorem bins6 : bins six E6 =
    List.replicate 6 0 ++ List.replicate 8 1 ++ List.replicate 7 2 ++
    List.replicate 8 3 ++ List.replicate 6 4 ++ [6] := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem bins7 : bins seven E7 =
    List.replicate 20 0 ++ List.replicate 10 2 ++ List.replicate 16 3 ++
    List.replicate 16 5 ++ [8] := by decide +kernel

def term (e : Ray n) (b : ℤ) := sin (2*π*((b:ℝ)/e.N)) * ((b:ℝ)/e.N)
def total (e : Ray n) (T : Table n) := ((bins e T).map e.term).sum

theorem total_eq (e : Ray n) (T : Table n) :
    e.total T = (T.roots.map fun l => e.term (e.pairing l)).sum := by
  unfold total bins
  rw [((List.perm_insertionSort _ _).map _).sum_eq,List.map_map]
  rfl

end Ray

end
end PolarHeat.Exceptional
