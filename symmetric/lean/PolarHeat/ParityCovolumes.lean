/-
Relative covolumes of the three parity lattices in an orthogonal frame.
-/
import PolarHeat.DiscreteHalfGrid
import PolarHeat.EvenMirrors
import PolarHeat.TorusCovolume

open MeasureTheory Finset Module
open scoped RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} {f : Fin (n+1) → V} {r : ℝ} {x y : V}
    {L M : Submodule ℤ V}

open PDE

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open ZLattice

theorem Chart.covolumes (h : Chart r f) :
    0 < covolume (half f) volume ∧
    covolume (even f) volume = 2 * covolume (cube f) volume ∧
    covolume (cube f) volume = 2 * covolume (half f) volume := by
  haveI := h.discrete_grid le_rfl
  haveI := h.discrete_grid (cube_le f)
  haveI := h.discrete_grid ((even_le f).trans (cube_le f))
  haveI := h.full le_rfl
  haveI := h.full (even_le f)
  haveI := h.full ((even_le f).trans (cube_le f))
  have he := covolume_div_covolume_eq_relIndex' _ _ (even_le f)
  have ht := covolume_div_covolume_eq_relIndex' _ _ (cube_le f)
  rw [h.even_index,Nat.cast_ofNat] at he
  rw [h.half_index,Nat.cast_ofNat] at ht
  exact ⟨covolume_pos _ _,(div_eq_iff (covolume_ne_zero _ _)).mp he,
    (div_eq_iff (covolume_ne_zero _ _)).mp ht⟩

end
end PolarHeat.ClassicalType
