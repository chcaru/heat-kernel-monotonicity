/-
Every extra orthogonal symmetry preserves the flat distance from the pole.
-/
import PolarHeat.ExtraSymmetry
import PolarHeat.Quotient

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {T : V ≃ₗᵢ[ℝ] V} {f : V → ℝ}

namespace Extra
variable [FiniteDimensional ℝ V] (h : Extra R L n T)
include h

variable [DiscreteTopology L]

lemma shorter (x : V) : ‖proj L (T x)‖ ≤ ‖proj L x‖ := by
  obtain ⟨y,hy,hc⟩ := short_lift (proj L x)
  have he : proj L (T y) = proj L (T x) := proj_eq.mpr
    (by rw [← map_sub]; exact (h.periods _).mp (proj_eq.mp hy))
  rw [← he,← hy,cell_dist.mp hc,← T.norm_map y]
  exact proj_short _ _

theorem length (x : V) : ‖proj L (T x)‖ = ‖proj L x‖ :=
  le_antisymm (h.shorter x) (by simpa using h.inverse.shorter (T x))

end Extra
end
end PolarHeat.Harmonic
