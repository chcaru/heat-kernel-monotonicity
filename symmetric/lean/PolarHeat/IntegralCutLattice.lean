/-
The full and intermediate D lattices have different integral periods.
-/
import PolarHeat.SignedCutRow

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

theorem Family.full_cut (h : Family r s l m f R) (p : CentralForm R L)
    (hn : 4 ≤ n) (hl : l = 0) (he : L = half f) :
    CutRow R L (cube f) (r*((n:ℝ)+1)/4) r := by
  have ha := h.spin_cut p hn hl (he.symm ▸ h.half_out)
  rwa [inf_eq_right.mpr (show cube f ≤ L by rw [he]; exact cube_le f)] at ha

theorem Family.intermediate_cut (h : Family r s l m f R) (p : CentralForm R L)
    (hn : 4 ≤ n) (hl : l = 0) (he : ¬ L ≤ cube f) (hc : ¬cube f ≤ L) :
    CutRow R L (even f) (r*((n:ℝ)+1)/4) r := by
  have ha := h.spin_cut p hn hl he
  have hd := (h.model p).lo
  rcases integral_options (le_inf hd (even_le f)) inf_le_right with he'|he'
  · rwa [he'] at ha
  exact (hc (he' ▸ (show L ⊓ cube f ≤ L from inf_le_left))).elim

end
end PolarHeat.ClassicalType
