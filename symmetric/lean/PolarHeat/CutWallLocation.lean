/-
A single active affine wall at the constructed cut point.
-/
import PolarHeat.LongestWall
import PolarHeat.SubgroupLine

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

theorem Longest.wall (hi : Longest R z i) (p : Periods R L Q) (h : Cutting L H z (part R z i))
    (hq : Q ≤ H) :
    |⟪(R i).a,cutPoint z (part R z i)⟫| = 1 ∧
    ∀ j, j ≠ i → |⟪(R j).a,cutPoint z (part R z i)⟫| < 1 := by
  have hc := p.central h.toOutside hq
  constructor
  · rw [Cutting.point_line,inner_add_right,real_inner_smul_right,
      inner_sub_right,p.on_axis,sub_self,mul_zero,add_zero]
    rcases (hc i).resolve_left hi.1 with e|e <;> simp [e]
  intro j hj
  have ha := hi.part_lt p hc hj
  have hb : |⟪(R j).a,z⟫| ≤ 1 := by
    rcases hc j with e|e|e <;> simp [e]
  rw [cutPoint,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul,abs_mul,abs_of_pos h.left,abs_of_pos h.range.1]
  linarith [mul_lt_mul_of_pos_left ha h.left,mul_le_mul_of_nonneg_left hb h.range.1.le]

theorem average (R : ι → Factor V) (z : V) (i : ι) :
    z - part R z i = (1/2:ℝ) • (z + Harmonic.reflect (R i).a z) := by
  rw [Harmonic.Alcove.reflected,real_inner_comm (R i).a z,part,axis,corootOf]
  module

end
end PolarHeat.Deck
