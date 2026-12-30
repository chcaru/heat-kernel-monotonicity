/-
Exact rational parts for the three exceptional edges, with the original unscaled chords.
-/
import PolarHeat.ExceptionalReciprocal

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

theorem rational_values : rationalRoots E6 = -125/12 ∧ rationalRoots E7 = 351/20 ∧
    rationalRoots E8 = -1312/105 := by
  rw [rationalRoots,rationalRoots,rationalRoots,root_totals6,root_totals7,root_totals8]
  norm_num [reciprocalFactor,evaluate,
    show E6.e.c=1 by rfl,show E6.e.b=2 by rfl,show E6.e.N=5 by rfl,
    show E7.e.c=2 by rfl,show E7.e.b=2 by rfl,show E7.e.N=6 by rfl,
    show E8.e.c=2 by rfl,show E8.e.b=3 by rfl,show E8.e.N=8 by rfl]

end
end PolarHeat.Exceptional
