/-
Bounding a shortest integral representative by comparison with the unit coset.
-/
import PolarHeat.IntegralCutLattice
import PolarHeat.OddPoint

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

lemma Chart.unit_bound (h : Chart r f) (hz : z ∈ cube f)
    (hc : InCell (even f) z) : ‖z‖^2 ≤ r := by
  rw [cube_eq f 0] at hz
  rcases parity (double_mem f 0) hz with ha|ha
  · have he := hc.2 _ ha
    simp only [sub_zero,sub_self,norm_zero] at he
    simpa [le_antisymm he (norm_nonneg z)] using h.positive.le
  have he := hc.2 _ ha
  rw [sub_zero,sub_sub_cancel] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (h.size 0)

end
end PolarHeat.ClassicalType
