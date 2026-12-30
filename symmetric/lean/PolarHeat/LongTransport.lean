/-
Only the six long roots contribute, including at a zero coordinate.
-/
import PolarHeat.TransportRootSum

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

include h in
theorem Data.six_terms (hs : Simple R) (x : V) :
    transportSum R x = -longs regularG (entry r f x 0) (entry r f x 1) (entry r f x 2) / (2*r) := by
  obtain ⟨ha,hb⟩ := h.long_length 0 1 (by decide)
  obtain ⟨hc,hd⟩ := h.long_length 0 2 (by decide)
  obtain ⟨he,hk⟩ := h.long_length 1 2 (by decide)
  rw [h.nine_terms hs]
  norm_num [Fin.sum_univ_succ,nineM,nine,entry,longs,ha,hb,hc,hd,he,hk,inner_add_left,inner_sub_left]
  ring

end
end PolarHeat.ClassicalType
