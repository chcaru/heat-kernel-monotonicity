/-
The three positive comparison domains give exactly the required types of Euclidean period lattice.
-/
import PolarHeat.FlatFrames
import PolarHeat.PositiveForms

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y : V} {r : ℝ}

theorem PDE.HexFrame.block (h : HexFrame r x y) : Block (hex x y) := by
  refine .triangular (r/2) _ _ (half_pos h.pos) ?_ ?_ ?_
  · rw [h.first];ring
  · rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_pow,norm_add_sq_real,
      h.first,h.last,h.ortho];ring
  rw [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,h.first,h.ortho];ring

theorem PDE.PositiveForm.flat_list [Fintype ι] (h : PositiveForm R L) : FlatList L := by
  cases h with
  | box _ _ hf _ _ => exact hf.hf.flat_list
  | triangle _ _ _ hf _ _ => exact hf.block.list
  | four _ _ _ _ _ hu _ _ =>
    have c := hu.claw
    exact (Block.checkerboard _ _ _ _ _ c.hp c.hx c.ha c.hb c.hc c.hxa c.hxb c.hxc c.hab
      c.hac c.hbc).list
end
end PolarHeat
