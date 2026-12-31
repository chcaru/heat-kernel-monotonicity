/-
Recover four equally scaled orthogonal axes from any trivalent Gram system.
-/
import PolarHeat.D4NodeAngles
import PolarHeat.Claw

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

def rotated (x a b c : V) : Fin 4 → V :=
  ![(1/2:ℝ) • (a+b),(1/2:ℝ) • (a-b),x - (1/2:ℝ) • (a+b),c-x+(1/2:ℝ) • (a+b)]

set_option maxHeartbeats 800000 in
lemma rotation (g : Claw r x a b c) : axes (rotated x a b c) r := by
  intro i j
  have h (v : V) (hv : ‖v‖^2 = 2*r) : ⟪v,v⟫ = 2*r := (real_inner_self_eq_norm_sq v).trans hv
  fin_cases i <;> fin_cases j <;>
    simp only [rotated,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.zero_eta,
      Fin.mk_one,Fin.reduceFinMk,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right,
      real_inner_comm x a,real_inner_comm x b,real_inner_comm x c,real_inner_comm a b,
      real_inner_comm a c,real_inner_comm b c,g.hxa,g.hxb,g.hxc,g.hab,g.hac,g.hbc,
      h _ g.hx,h _ g.ha,h _ g.hb,h _ g.hc] <;> norm_num [Fin.ext_iff] <;> ring
end FlatBlocks
end
end PolarHeat
