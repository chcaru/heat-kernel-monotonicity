/-
Lie brackets of two root rotations split into the sum and difference frequencies.
-/
import PolarHeat.SignedRootSpace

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

theorem flat_spin (x : F) : ⁅M.P x,M.P (M.spin a u v)⁆ =
    -(⟪a,x⟫ • ⁅M.P u,M.P v⁆) + ⟪b,x⟫ • ⁅M.gen a u,M.gen b v⁆ := by
  rw [M.P_spin,Bracket.derive,Bracket.flip (M.P x) (M.gen a u),M.gen_flat ha hu,
    M.flat_gen hb hv,Bracket.neg_left,Bracket.smul_left,Bracket.smul_right]

theorem gen_comm (x : F) : ⁅⁅M.gen a u,M.gen b v⁆,M.P x⁆ =
    ⟪b,x⟫ • M.P (M.spin a u v) - ⟪a,x⟫ • M.P (M.spin b v u) := by
  rw [Bracket.action,M.gen_flat hb hv,M.gen_flat ha hu,Bracket.smul_right,Bracket.smul_right,
    M.P_spin,M.P_spin]

theorem tangent_comm (x : F) : ⁅⁅M.P u,M.P v⁆,M.P x⁆ =
    ⟪b,x⟫ • M.P (M.spin b v u) - ⟪a,x⟫ • M.P (M.spin a u v) := by
  rw [Bracket.action,Bracket.flip (M.P v) (M.P x),Bracket.flip (M.P u) (M.P x),
    M.flat_gen hb hv,M.flat_gen ha hu,Bracket.neg_right,Bracket.smul_right,Bracket.neg_right,
    Bracket.smul_right,Bracket.flip (M.P u) (M.gen b v),Bracket.flip (M.P v) (M.gen a u),
    M.P_spin,M.P_spin]
  simp

theorem plus_flat (x : F) :
    ⁅M.P x,M.P (M.spin a u v - M.spin b v u)⁆ =
      ⟪a+b,x⟫ • (⁅M.gen a u,M.gen b v⁆ - ⁅M.P u,M.P v⁆) := by
  rw [map_sub,Bracket.sub_right,M.flat_spin ha hb hu hv,M.flat_spin hb ha hv hu,
    Bracket.flip (M.P v) (M.P u),Bracket.flip (M.gen b v) (M.gen a u),inner_add_left]
  module

theorem minus_flat (x : F) :
    ⁅M.P x,M.P (M.spin a u v + M.spin b v u)⁆ =
      ⟪a-b,x⟫ • -(⁅M.gen a u,M.gen b v⁆ + ⁅M.P u,M.P v⁆) := by
  rw [map_add,Bracket.add_right,M.flat_spin ha hb hu hv,M.flat_spin hb ha hv hu,
    Bracket.flip (M.P v) (M.P u),Bracket.flip (M.gen b v) (M.gen a u),inner_sub_left]
  module
end SymmetricPair
end
end PolarHeat
