/-
Regular root data imply all nine strict coordinate tests in the transport equation.
-/
import PolarHeat.LongTransport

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
theorem Data.inside_of_generic (hs : Simple R) (hx : Generic R x) : Inside r f x := by
  have ha (i : Fin 9) : active ⟪nine r f i,x⟫ := by
    obtain ⟨j,hv,-⟩ := h.nine_index hs i
    rcases hv with hv|hv
    · rw [hv];exact hx j
    · rw [hv,inner_neg_left];exact (hx j).neg
  constructor
  · exact ha 0
  · exact ha 1
  · exact ha 2
  · unfold entry;rw [← inner_sub_left];exact ha 3
  · unfold entry;rw [← inner_add_left];exact ha 4
  · unfold entry;rw [← inner_sub_left];exact ha 5
  · unfold entry;rw [← inner_add_left];exact ha 6
  · unfold entry;rw [← inner_sub_left];exact ha 7
  · unfold entry;rw [← inner_add_left];exact ha 8

end
end PolarHeat.ClassicalType
