/-
Relations between rotation and tangent brackets when the sum frequency is absent.
-/
import PolarHeat.RootPlaneAction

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

theorem spin_vanish (hs : M.Missing (a+b)) (hd : M.Missing (a-b)) : M.spin a u v = 0 := by
  have hv' := M.spin_mem ha hb hu hv hs
  rwa [hd.2,Submodule.mem_bot] at hv'

theorem gen_transition (hs : M.Missing (a+b)) (hne : a-b ≠ 0) :
    M.gen (a-b) (M.spin a u v) = -⁅M.P u,M.P v⁆ := by
  rw [gen,M.flat_mixed ha hb hu hv hs,dual_pair hne,neg_one_smul]

theorem mixed_action (hs : M.Missing (a+b)) (x : F) :
    M.ad ⁅M.P u,M.P v⁆ x = -⟪a-b,x⟫ • M.spin a u v := by
  apply M.inj
  rw [M.P_ad (M.bracket_mem ..),M.tangent_comm ha hb hu hv,M.spin_swap ha hb hu hv hs,
    map_smul,inner_sub_left]
  module
end SymmetricPair
end
end PolarHeat
