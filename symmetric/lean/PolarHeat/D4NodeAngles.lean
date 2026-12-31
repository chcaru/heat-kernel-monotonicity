/-
The four coordinate generators have the required edge lengths and angles.
-/
import PolarHeat.D4NodeGenerators

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

theorem axes.block {f : Fin 4 → V} (h : axes f r) (hr : 0 < r) : Block (even f) := by
  unfold axes at h
  rw [nodes]
  refine .checkerboard _ _ _ _ _ hr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_sub_left,
      inner_add_right,inner_sub_right,h] <;>
    norm_num [Fin.ext_iff] <;> ring
end FlatBlocks
end
end PolarHeat
