/-
The spin rows before separating the integral sublattice.
-/
import PolarHeat.DoubledCutRow

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem Family.spin_cut (h : Family r s l m f R) (p : CentralForm R L)
    (hn : 4 ≤ n) (hl : l = 0) (he : ¬ L ≤ cube f) :
    CutRow R L (L ⊓ cube f) (r*((n:ℝ)+1)/4) r := by
  have d := h.model p
  obtain ⟨z,hz,hz'⟩ := d.shortest he
  obtain ⟨i,hi,hw⟩ := h.pair_touched p.toSimple hz'
    (show (0 : Fin (n+1)) ≠ ⟨1,by omega⟩ by simp)
  refine ⟨?_,?_,z,i,hz,hi,h.spin_length hz',hw⟩
  · rw [Deck.compact_of_full (h.full_span p.toSimple),h.lattice p.toSimple,base,hl,
      if_neg (lt_irrefl _)]
    exact le_inf d.lo (even_le f)
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  nlinarith [h.positive]

end
end PolarHeat.ClassicalType
