/-
The affine mirror inequalities give exactly the closed and open simplices.
-/
import PolarHeat.SimplexCoordinates

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

namespace Ordered

namespace Coordinates
variable (c : Coordinates k V)

lemma simplex_iff (x : V) : c.simplex x ↔ x ∈ region (panels c.axes) := by
  have hp := mul_pos two_pos (pow_pos (c.pos 0) 2)
  simp [simplex,region,panels,Mirror.Holds,Mirror.cut,c.cutoff,inner_sub_left,c.scaled]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← mul_le_mul_iff_right₀ hp,mul_one]
    constructor <;> intro h <;> linarith
  · exact (mul_nonneg_iff_of_pos_left hp).symm
  exact forall_congr' fun _ => by rw [mul_le_mul_iff_right₀ hp]

lemma inside_iff (x : V) : c.inside x ↔ InteriorPoint (panels c.axes) x := by
  have hp := mul_pos two_pos (pow_pos (c.pos 0) 2)
  simp [inside,InteriorPoint,panels,Mirror.cut,c.cutoff,inner_sub_left,c.scaled]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← mul_lt_mul_iff_right₀ hp,mul_one]
    constructor <;> intro h <;> linarith
  · exact (mul_pos_iff_of_pos_left hp).symm
  exact forall_congr' fun _ => by rw [mul_lt_mul_iff_right₀ hp]

end Coordinates
end Ordered

end
end PolarHeat.Harmonic
