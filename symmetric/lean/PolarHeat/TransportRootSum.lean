/-
Express the transport sum in the frame of any signed root family of type B3 with multiplicities one and two.
-/
import PolarHeat.NineEnumeration
import PolarHeat.ExtendedTransport
import PolarHeat.SolveTransport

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

def transportSum (R : ι → Factor V) (x : V) :=
  ∑ i, (R i).m/2 * ((R i).m/2-1) * ‖(R i).a‖^2 * regularG ⟪(R i).a,x⟫

include h in
theorem Data.nine_terms (hs : Simple R) (x : V) :
    transportSum R x = ∑ i, (nineM i:ℝ)/2 * ((nineM i:ℝ)/2-1) *
      ‖nine r f i‖^2 * regularG ⟪nine r f i,x⟫ := by
  obtain ⟨e,he⟩ := h.nine_equiv hs
  unfold transportSum
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  obtain ⟨ha,hm⟩ := he i
  rcases ha with ha|ha <;> simp [hm,ha,regularG_even _]

end
end PolarHeat.ClassicalType
