/-
The absent sum space forces a single transition, symmetric in the two vectors.
-/
import PolarHeat.MixedBrackets

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b)
include ha hb hu hv

theorem sum_root : M.spin a u v - M.spin b v u ∈ M.rootSpace (a+b) := by
  apply M.mem_root.mpr
  intro x y
  apply M.inj
  rw [M.P_jac,M.plus_flat ha hb hu hv,Bracket.smul_left,Bracket.sub_left,
    M.gen_comm ha hb hu hv,M.tangent_comm ha hb hu hv,map_smul,map_sub,inner_add_left,inner_add_left]
  module

theorem diff_root : M.spin a u v + M.spin b v u ∈ M.rootSpace (a-b) := by
  apply M.mem_root.mpr
  intro x y
  apply M.inj
  rw [M.P_jac,M.minus_flat ha hb hu hv,Bracket.smul_left,Bracket.neg_left,
    Bracket.add_left,M.gen_comm ha hb hu hv,M.tangent_comm ha hb hu hv,
    map_smul,map_add,inner_sub_left,inner_sub_left]
  module

def Missing (a : F) : Prop := a ≠ 0 ∧ M.rootSpace a = ⊥

variable (gap : M.Missing (a+b))
include gap

theorem spin_swap : M.spin a u v = M.spin b v u := by
  have he := M.sum_root ha hb hu hv
  rw [gap.2,Submodule.mem_bot] at he
  exact sub_eq_zero.mp he

theorem spin_mem : M.spin a u v ∈ M.rootSpace (a-b) := by
  have he := M.diff_root ha hb hu hv
  rw [← M.spin_swap ha hb hu hv gap,← two_smul ℝ] at he
  exact (smul_mem_iff _ two_ne_zero).mp he

theorem gen_pair : ⁅M.gen a u,M.gen b v⁆ = ⁅M.P u,M.P v⁆ := by
  have he := M.plus_flat ha hb hu hv (rescaled (a+b))
  rw [M.spin_swap ha hb hu hv gap,sub_self,map_zero,Bracket.zero_right,dual_pair gap.1,
    one_smul] at he
  exact sub_eq_zero.mp he.symm

theorem flat_mixed (x : F) :
    ⁅M.P x,M.P (M.spin a u v)⁆ = -⟪a-b,x⟫ • ⁅M.P u,M.P v⁆ := by
  rw [M.flat_spin ha hb hu hv,M.gen_pair ha hb hu hv gap,inner_sub_left]
  module
end SymmetricPair
end
end PolarHeat
