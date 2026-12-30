/-
The invariant transport coefficient as a sum over all restricted roots in an open chamber.
-/
import PolarHeat.NineRegular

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

variable [FiniteDimensional ℝ V]

include h in
lemma Data.transport_generic (hs : Simple R) {A : V → ℝ} (ha : TransportInput R A)
    (hx : Generic R x) : A x = 14*π^2/r + transportSum R x := by
  have hi := h.inside_of_generic hs hx
  rw [h.interior_formula hs ha hi,h.six_terms hs,primitive,longs,longs,
    regularG_active hi.d.ne,regularG_active hi.e.ne,regularG_active hi.f.ne,
    regularG_active hi.g.ne,regularG_active hi.h.ne,regularG_active hi.i.ne]
  ring

end
end PolarHeat.ClassicalType
